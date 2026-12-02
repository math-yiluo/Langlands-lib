import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.FieldMultiplicationIsogenyProof
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeFiniteTorsion
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.Derived.CentralIntersectionReduction

/-! # Multiplication by a positive integer on an extension of an abelian variety by a split torus

Over a field `k`, let `G` be a commutative group scheme with a presentation as an extension of
an abelian variety `B` by a split torus `T`. If `G` is separated and locally of finite type
over `k`, then for every `n > 0` the kernel of multiplication by `n` on `G` is finite over `k`,
and multiplication by `n` is locally quasi-finite. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.SplitSemiabelianMultiplication

open GroupScheme

/-- Two composites that agree as morphisms of schemes agree on points. -/
lemma apply_eq_of_comp_eq {X Y Z V : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ V} {f' : X ⟶ Z}
    {g' : Z ⟶ V} (h : f ≫ g = f' ≫ g') (x : X) : g (f x) = g' (f' x) := by
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

/-- Multiplication by `n` in the additive notation of commutative group schemes is the
integer multiplication `multiplication G n` of the underlying group object. -/
theorem groupHom_nsmul_id {S : Scheme.{u}} (G : CommGroupScheme S) (n : ℕ) :
    CommGroupScheme.groupHom (n • 𝟙 G) = multiplication G.toGrp (n : ℤ) := by
  change Additive.toMul (n • Additive.ofMul (𝟙 G.toGrp)) = (𝟙 G.toGrp) ^ (n : ℤ)
  rw [toMul_nsmul, toMul_ofMul, zpow_natCast]

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The kernel of the quotient map of a split semiabelian presentation is a split torus. -/
theorem isSplitTorus_kernel (P : SplitSemiabelianPresentation G) :
    IsSplitTorus (GroupScheme.kernel (CommGroupScheme.groupHom P.quotientMap)) :=
  ⟨ULift.{u} (Fin P.torusRank), inferInstance, ⟨{
    hom := CommGroupScheme.groupHom P.torusIso.inv
    inv := CommGroupScheme.groupHom P.torusIso.hom
    hom_inv_id := congrArg CommGroupScheme.groupHom P.torusIso.inv_hom_id
    inv_hom_id := congrArg CommGroupScheme.groupHom P.torusIso.hom_inv_id }⟩⟩

/-- For `n > 0`, the kernel of multiplication by `n` on a separated, locally finite type
extension of an abelian variety by a split torus over a field is finite. -/
theorem isFinite_kernel_multiplication [IsSeparated G.X.hom] [LocallyOfFiniteType G.X.hom]
    (P : SplitSemiabelianPresentation G) (n : ℕ) (hn : 0 < n) :
    IsFinite (GroupScheme.kernel (multiplication G.toGrp (n : ℤ))).X.hom := by
  classical
  have hSpecFin : Finite (Spec (CommRingCat.of k)) := inferInstanceAs (Finite (PrimeSpectrum k))
  have hSpecSub : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let B := P.quotient
  let q : G.toGrp ⟶ B.toGrp := CommGroupScheme.groupHom P.quotientMap
  let m := multiplication G.toGrp (n : ℤ)
  let K := GroupScheme.kernel m
  let iK := (kernelι m).hom.hom.left
  let c : K ⟶ B.toGrp := kernelι m ≫ q
  have hBsep : IsSeparated B.X.hom := inferInstance
  have hBfin : IsFinite (multiplication B.toGrp (n : ℤ)).hom.hom.left :=
    (fieldMultiplicationIsogeny k B.toGrp B.smooth B.proper B.geometricallyConnected n hn).1
  -- the torus `T` and its `n`-torsion
  let T := GroupScheme.kernel q
  have hT : RelativeMultiplicativeType.IsMultiplicativeType T :=
    .of_isDiagonalizable (isSplitTorus_kernel P).isRelativeDiagonalizable
  let mT := multiplication hT.commGroupScheme.toGrp (n : ℤ)
  have hTn : IsFinite (GroupScheme.kernel mT).X.hom := hT.torsion_isFinite n hn
  have hTnfin : Finite (GroupScheme.kernel mT).X.left :=
    HomIsogeny.finite_points_over_field (GroupScheme.kernel mT).X.hom
  let ιT := (kernelι q).hom.hom.left
  let ιTn := (kernelι mT).hom.hom.left
  -- the kernel of `c` injects into the `n`-torsion of the torus
  let Kc := GroupScheme.kernel c
  let ιc := (kernelι c).hom.hom.left
  have hclaim : ∀ p : Kc.X.left, iK (ιc p) ∈ ιT '' Set.range ιTn := by
    intro p
    have h1 : q.hom.hom.left (iK (ιc p)) = η[B.X].left (Kc.X.hom p) :=
      apply_eq_of_comp_eq (f := ιc) (g := iK ≫ q.hom.hom.left)
        (kernel_isPullback_scheme c).w p
    obtain ⟨t, ht1, ht2⟩ :=
      Scheme.exists_preimage_of_isPullback (kernel_isPullback_scheme q) _ _ h1
    have hnat : mT.hom.hom.left ≫ ιT = ιT ≫ m.hom.hom.left :=
      congrArg (fun f => f.hom.hom.left) (multiplication_naturality (kernelι q) (n : ℤ))
    have hone : η[T.X].left ≫ ιT = η[G.X].left :=
      congrArg (fun f => f.left) (IsMonHom.one_hom (kernelι q).hom.hom)
    have h2 : ιT (mT.hom.hom.left t) = ιT (η[T.X].left (K.X.hom (ιc p))) := by
      refine (apply_eq_of_comp_eq hnat t).trans ?_
      refine (congrArg m.hom.hom.left ht1).trans ?_
      refine (apply_eq_of_comp_eq (kernel_isPullback_scheme m).w (ιc p)).trans ?_
      simp only
      rw [← hone, Scheme.Hom.comp_apply]
    have h3 := ιT.isClosedEmbedding.injective h2
    obtain ⟨s, hs1, -⟩ :=
      Scheme.exists_preimage_of_isPullback (kernel_isPullback_scheme mT) _ _ h3
    exact ⟨ιTn s, ⟨s, rfl⟩, by rw [hs1, ht1]⟩
  have hinj : Function.Injective (fun p : Kc.X.left => iK (ιc p)) :=
    iK.isClosedEmbedding.injective.comp ιc.isClosedEmbedding.injective
  have hKcfin : Finite Kc.X.left := by
    have hS : (ιT '' Set.range ιTn).Finite := (@Set.finite_range _ _ ιTn hTnfin).image ιT
    have hR : (Set.range (fun p : Kc.X.left => iK (ιc p))).Finite :=
      hS.subset (Set.range_subset_iff.mpr hclaim)
    have := hR.to_subtype
    exact Finite.of_injective_finite_range hinj
  have hKcLFT : LocallyOfFiniteType Kc.X.hom := by
    rw [← Over.w (kernelι c).hom.hom, ← Over.w (kernelι m).hom.hom]
    infer_instance
  have hKcQC : QuasiCompact Kc.X.hom := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have hKc : IsFinite Kc.X.hom := isFinite_hom_of_finite_left Kc.X hKcfin
  -- every point of the kernel of `[n]` maps into the finite set `[n]_B⁻¹ {0}`
  let SB := (multiplication B.toGrp (n : ℤ)).hom.hom.left ⁻¹' Set.range η[B.X].left
  have hSB : SB.Finite := by
    have : Finite (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of k)))).left :=
      hSpecFin
    exact Scheme.Hom.finite_preimage _ (Set.finite_range _)
  have hcover : ∀ x : K.X.left, c.hom.hom.left x ∈ SB := by
    intro x
    refine ⟨K.X.hom x, ?_⟩
    have hnat : m.hom.hom.left ≫ q.hom.hom.left =
        q.hom.hom.left ≫ (multiplication B.toGrp (n : ℤ)).hom.hom.left :=
      congrArg (fun f => f.hom.hom.left) (multiplication_naturality q (n : ℤ))
    have hone : η[G.X].left ≫ q.hom.hom.left = η[B.X].left :=
      congrArg (fun f => f.left) (IsMonHom.one_hom q.hom.hom)
    change η[B.X].left (K.X.hom x) =
      (multiplication B.toGrp (n : ℤ)).hom.hom.left (q.hom.hom.left (iK x))
    refine Eq.trans ?_ (apply_eq_of_comp_eq hnat (iK x))
    refine Eq.trans ?_ (congrArg q.hom.hom.left
      (apply_eq_of_comp_eq (kernel_isPullback_scheme m).w x).symm)
    simp only
    rw [← hone, Scheme.Hom.comp_apply]
  have hfib : (c.hom.hom.left ⁻¹' SB).Finite := by
    refine hSB.preimage' fun b _ => ?_
    by_cases hb : ∃ x, c.hom.hom.left x = b
    · obtain ⟨x, rfl⟩ := hb
      exact HomIsogeny.finite_preimage_image_point c x
    · convert Set.finite_empty
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hb ⟨x, hx⟩
  have hKfin : Finite K.X.left := by
    have huniv : c.hom.hom.left ⁻¹' SB = Set.univ := Set.eq_univ_of_forall hcover
    rw [huniv] at hfib
    exact Set.finite_univ_iff.mp hfib
  have hKLFT : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w (kernelι m).hom.hom]
    infer_instance
  have hKQC : QuasiCompact K.X.hom := (quasiCompact_iff_compactSpace _).mpr inferInstance
  exact isFinite_hom_of_finite_left K.X hKfin

/-- For `n > 0`, multiplication by `n` on a separated, locally finite type extension of an
abelian variety by a split torus over a field is locally quasi-finite. -/
theorem locallyQuasiFinite_multiplication [IsSeparated G.X.hom] [LocallyOfFiniteType G.X.hom]
    (P : SplitSemiabelianPresentation G) (n : ℕ) (hn : 0 < n) :
    LocallyQuasiFinite (multiplication G.toGrp (n : ℤ)).hom.hom.left := by
  have := isFinite_kernel_multiplication P n hn
  have : LocallyOfFiniteType ((multiplication G.toGrp (n : ℤ)).hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFiniteType (multiplication G.toGrp (n : ℤ)).hom.hom.left :=
    locallyOfFiniteType_of_comp _ G.X.hom
  exact HomIsogeny.locallyQuasiFinite_of_finite_kernel _

end Langlands.AbelianScheme.SplitSemiabelianMultiplication
