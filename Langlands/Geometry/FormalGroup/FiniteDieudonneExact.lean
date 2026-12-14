import Langlands.Geometry.FormalGroup.FiniteDieudonnePointExactness
import Langlands.GroupScheme.Cartier.FiniteAffineExactness
import Mathlib.Algebra.Module.Injective

/-! # Reflection of fppf exactness by primitive covectors -/

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace Langlands.FiniteDieudonneModule

open DieudonneCovectors GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism
open GroupScheme.Cartier.FiniteDual FiniteDieudonneRealization CommGroupScheme

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "E" => TorsionValues p k

/-- Division of a torsion value by a nonzero Witt scalar, using a fraction representative. -/
def divideValue (a : W) (x : E) : E :=
  fractionClass (p := p) (k := k) ((Submodule.Quotient.mk_surjective _ x).choose / algebraMap W L a)

theorem smul_divideValue {a : W} (ha : a ≠ 0) (x : E) : a • divideValue a x = x := by
  have h : algebraMap W L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective W L)).mpr ha
  rw [divideValue, ← map_smul, Algebra.smul_def, mul_div_cancel₀ _ h]
  exact (Submodule.Quotient.mk_surjective _ x).choose_spec

theorem torsionValues_baer (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] : Module.Baer (WittVector p k) (TorsionValues p k) := by
  intro I g
  rcases IsPrincipalIdealRing.principal I with ⟨a,rfl⟩
  rcases eq_or_ne a 0 with rfl|ha
  · refine ⟨0,fun x hx => ?_⟩
    rw [Submodule.span_zero_singleton] at hx
    subst hx
    exact (map_zero g).symm
  let x := g ⟨a,Submodule.subset_span (Set.mem_singleton _)⟩
  refine ⟨LinearMap.toSpanSingleton (WittVector p k) _ (divideValue a x),fun b hb => ?_⟩
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_smul, LinearMap.toSpanSingleton_apply, smul_divideValue ha]
  exact (map_smul g r ⟨a,Submodule.subset_span (Set.mem_singleton _)⟩).symm

variable {T U Z : FinitePGroupScheme p k}

theorem dual_surjective_of_injective (hp : PrimitiveCartierPairingStatement p k)
    {q : U.G ⟶ Z.G} (hq : Function.Injective (finitePullback p k U Z q).val) :
    Function.Surjective (finitePullback p k Z.dual U.dual (schemeDualMap q)).val := by
  obtain ⟨e,_,he⟩ := hp
  intro y
  obtain ⟨a,ha⟩ := (torsionValues_baer p k).extension_property (pullbackCovector p k q) hq (e Z y)
  refine ⟨(e U).symm a,(e Z).injective ?_⟩
  exact (he U Z q ((e U).symm a)).trans (by rw [LinearEquiv.apply_symm_apply,ha])

section Affine

variable {R : CommRingCat.{u}} {G H J : CommGroupScheme (Spec R)}

private theorem affine_mono {X Y : Over (Spec R)} (i : X ⟶ Y)
    (hi : ∀ B : CommAlgCat.{u} R, Function.Injective (fun x : affineTest B ⟶ X => x ≫ i)) :
    Mono i := by
  constructor
  intro S x y h
  apply Over.OverMorphism.ext
  apply S.left.affineCover.hom_ext
  intro j
  let V := Over.mk (S.left.affineCover.f j ≫ S.hom)
  let a : V ⟶ S := Over.homMk (S.left.affineCover.f j)
  have : IsAffine V.left := inferInstanceAs (IsAffine (S.left.affineCover.X j))
  obtain ⟨B,_,_,⟨e⟩⟩ := exists_iso_algSpec V
  have he : a ≫ x = a ≫ y := by
    apply (cancel_epi e.inv).mp
    apply hi (CommAlgCat.of R B)
    simp only [Category.assoc,h]
  exact congrArg (fun z => z.left) he

variable [IsFinite G.X.hom] [IsFinite H.X.hom] [IsFinite J.X.hom]

private theorem affine_kernel (i : G ⟶ H) (q : H ⟶ J)
    (hk : ∀ (B : CommAlgCat.{u} R) (x : affineTest B ⟶ H.X),
      x ≫ q.toMul.hom.hom = 1 ↔ ∃ y : affineTest B ⟶ G.X, y ≫ i.toMul.hom.hom = x) :
    GroupScheme.SubgroupFunctor.range (GroupScheme.kernelι q.toMul) =
      GroupScheme.SubgroupFunctor.range i.toMul := by
  have : IsAffine G.X.left := isAffine_of_isFinite G.toGrp
  have : IsAffine H.X.left := isAffine_of_isFinite H.toGrp
  have : IsClosedImmersion (GroupScheme.kernelι q.toMul).hom.hom.left :=
    GroupScheme.kernelι_isClosedImmersion _
  have : IsAffine (GroupScheme.kernel q.toMul).X.left :=
    isAffine_of_isAffineHom (GroupScheme.kernelι q.toMul).hom.hom.left
  have ha (V : Over (Spec R)) [IsAffine V.left] (x : V ⟶ H.X) :
      x ≫ q.toMul.hom.hom = 1 ↔ ∃ y : V ⟶ G.X, y ≫ i.toMul.hom.hom = x := by
    obtain ⟨C, _, _, ⟨e⟩⟩ := exists_iso_algSpec V
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (hk (CommAlgCat.of R C) (e.inv ≫ x)).mp (by
        rw [Category.assoc,hx,MonObj.comp_one])
      exact ⟨e.hom ≫ y,by rw [Category.assoc,hy,Iso.hom_inv_id_assoc]⟩
    · rintro ⟨y,rfl⟩
      apply (cancel_epi e.inv).mp
      rw [MonObj.comp_one, ← Category.assoc]
      exact (hk (CommAlgCat.of R C) _).mpr ⟨e.inv ≫ y,Category.assoc ..⟩
  ext V x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := GroupScheme.SubgroupFunctor.mem_range.mp hx
    obtain ⟨y,hy⟩ := (ha _ (GroupScheme.kernelι q.toMul).hom.hom).mp
      ((GroupScheme.mem_range_kernelι_iff q.toMul _).mp
        (GroupScheme.SubgroupFunctor.mem_range.mpr ⟨𝟙 _,Category.id_comp _⟩))
    exact GroupScheme.SubgroupFunctor.mem_range.mpr ⟨z ≫ y,by rw [Category.assoc,hy]⟩
  · intro hx
    obtain ⟨z,rfl⟩ := GroupScheme.SubgroupFunctor.mem_range.mp hx
    rw [GroupScheme.mem_range_kernelι_iff, Category.assoc,
      (ha _ i.toMul.hom.hom).mpr ⟨𝟙 _,Category.id_comp _⟩, MonObj.comp_one]

end Affine

private theorem appTop_of_pullback {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : H ⟶ G)
    (hf : Function.Injective (pullback f).hom) : Function.Injective f.hom.hom.left.appTop := by
  let φ : CommRingCat.of (hopfAlgebra G) ⟶ CommRingCat.of (hopfAlgebra H) :=
    CommRingCat.ofHom (pullback f).hom.toAlgHom.toRingHom
  have hs : Function.Injective (Spec.map φ).appTop := by
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (hopfAlgebra G))).hom).1
    apply hf
    change ((Scheme.ΓSpecIso _).hom ≫ φ) a = ((Scheme.ΓSpecIso _).hom ≫ φ) b
    rw [← Scheme.ΓSpecIso_naturality]
    exact congrArg (fun c => (Scheme.ΓSpecIso (CommRingCat.of (hopfAlgebra H))).hom c) hab
  let F : GroupScheme (Spec R) ⥤ Scheme.{u} := Grp.forget _ ⋙ Over.forget _
  let e := F.mapIso (hopfSpecIso G)
  have he : Spec.map φ ≫ e.hom = F.map (hopfSpecIso H).hom ≫ f.hom.hom.left := by
    change F.map ((hopfSpec R).map (pullback f).op) ≫ F.map (hopfSpecIso G).hom =
      F.map (hopfSpecIso H).hom ≫ F.map f
    rw [pullback_map]
    simp only [Functor.map_comp,Category.assoc,Iso.inv_hom_id_map,Category.comp_id]
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom.appTop).1
  apply hs
  change (Spec.map φ ≫ e.hom).appTop x = (Spec.map φ ≫ e.hom).appTop y
  rw [he,Scheme.Hom.comp_appTop]
  exact congrArg (fun z => (F.map (hopfSpecIso H).hom).appTop z) hxy


omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private theorem appTop_of_dual_mono (q : U.G ⟶ Z.G)
    [Mono (schemeDualMap q).toMul.hom.hom] : Function.Injective q.toMul.hom.hom.left.appTop := by
  let d : Z.dual.G ⟶ U.dual.G := schemeDualMap q
  have : Mono d.toMul.hom.hom := inferInstanceAs (Mono (schemeDualMap q).toMul.hom.hom)
  have : IsFinite (d.toMul.hom.hom.left ≫ U.dual.G.X.hom) := by rw [Over.w]; infer_instance
  have hc : IsClosedImmersion d.toMul.hom.hom.left :=
    (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨IsFinite.of_comp _ U.dual.G.X.hom,inferInstance⟩
  have : Module.Finite k (hopfAlgebra Z.G.toGrp) := hopfAlgebra_finite Z.G.toGrp
  have : Module.Finite k (hopfAlgebra U.G.toGrp) := hopfAlgebra_finite U.G.toGrp
  have : Coalgebra.IsCocomm k (hopfAlgebra Z.G.toGrp) := affineCoordinates_isCocomm Z.G
  have : Coalgebra.IsCocomm k (hopfAlgebra U.G.toGrp) := affineCoordinates_isCocomm U.G
  let φ : hopfAlgebra Z.G.toGrp →ₐc[k] hopfAlgebra U.G.toGrp := (pullback q.toMul).hom
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (dualBialgHom φ).toAlgHom.toRingHom)) := hc
  have hs : Function.Surjective (dualBialgHom φ) :=
    GroupScheme.CentralExtensionHopfSpec.surjective_of_isClosedImmersion
      (CommRingCat.ofHom (dualBialgHom φ).toAlgHom.toRingHom)
  apply appTop_of_pullback q.toMul
  intro x y hxy
  apply (bidualEquiv k (hopfAlgebra Z.G.toGrp)).injective
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := hs a
  exact congrArg (fun z => b z) hxy

/-- Affine fppf short exactness is equivalent to exactness of the reversed
sequence of primitive modules, given reconstruction and Cartier pairing. -/
theorem exact_iff (h : PrimitiveAffinePointReconstructionStatement p k)
    (hp : PrimitiveCartierPairingStatement p k) (i : T.G ⟶ U.G) (q : U.G ⟶ Z.G) :
    AffineFppfShortExact i q ↔ Function.Injective (finitePullback p k U Z q).val ∧
      Function.Exact (finitePullback p k U Z q).val (finitePullback p k T U i).val ∧
      Function.Surjective (finitePullback p k T U i).val := by
  refine ⟨finitePullback_exact_of_fppf h,?_⟩
  rintro ⟨hq,he,hi⟩
  have : Mono i.toMul.hom.hom := affine_mono _ (affine_injective_of_pullback_surjective h hi)
  have : Mono (schemeDualMap q).toMul.hom.hom := affine_mono _
    (affine_injective_of_pullback_surjective h (dual_surjective_of_injective hp hq))
  exact affineExact_of_quotient i q (quotient_of_injective_appTop i q
    (affine_kernel i q (affine_kernel_of_pullback_exact h he hi)) (appTop_of_dual_mono q))

end Langlands.FiniteDieudonneModule
