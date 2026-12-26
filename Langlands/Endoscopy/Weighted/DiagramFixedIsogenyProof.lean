import Langlands.Endoscopy.Weighted.DiagramFixedIsogeny
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AbelianScheme.RationalBaseChange
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Derived.CocenterQuotientStructuralReduction
import Langlands.GroupScheme.FiniteHomDimension
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.Rational.SplitTorusIsogenyOfLatticeMapsProof
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof
import Langlands.GroupScheme.Rational.TorusSplitQuotientIsogeny
import Batteries.Tactic.OpenPrivate

/-! # The fixed-to-quotient isogeny and its inverse on Lie algebras: proof -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u

open private Langlands.Geometry.Building.surjective_of_surjective_rationalPoints
  from Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof

namespace DiagramFixedIsogenyProof

section Formal

variable {F : Type u} [Field F] {T U W : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "S" => Spec (CommRingCat.of F)

/-- An automorphism, as an endomorphism of the commutative group. -/
private def aut (α : Aut T.toGrp) : T ⟶ T := Additive.ofMul α.asIso.hom

private theorem aut_mul (x y : Aut T.toGrp) : aut (x * y) = aut y ≫ aut x := rfl

private theorem aut_one : aut (1 : Aut T.toGrp) = 𝟙 T := rfl

/-- The powers of an automorphism, as endomorphisms of the commutative group. -/
private def pw (α : Aut T.toGrp) (i : ℕ) : T ⟶ T := aut (α ^ i)

private theorem pw_zero (α : Aut T.toGrp) : pw α 0 = 𝟙 T := by
  rw [pw, pow_zero, aut_one]

private theorem pw_succ (α : Aut T.toGrp) (i : ℕ) : pw α (i + 1) = aut α ≫ pw α i := by
  rw [pw, pw, pow_succ, aut_mul]

private theorem pw_succ' (α : Aut T.toGrp) (i : ℕ) : pw α (i + 1) = pw α i ≫ aut α := by
  rw [pw, pw, pow_succ', aut_mul]

private theorem norm_eq (α : Aut T.toGrp) (n : ℕ) :
    diagramTorusNorm α n = ∑ i ∈ Finset.range n, pw α i := rfl

/-- The norm is invariant under the automorphism on both sides. -/
private theorem comp_norm (α : Aut T.toGrp) (n : ℕ) (hα : α ^ n = 1) :
    aut α ≫ diagramTorusNorm α n = diagramTorusNorm α n ∧
      diagramTorusNorm α n ≫ aut α = diagramTorusNorm α n := by
  have hn : pw α n = 𝟙 T := by
    rw [pw, hα, aut_one]
  have h := Finset.sum_range_succ' (fun i => pw α i) n
  rw [Finset.sum_range_succ, hn, pw_zero] at h
  constructor
  · rw [norm_eq, Preadditive.comp_sum]
    simp only [pw_succ] at h
    exact (add_right_cancel h).symm
  · rw [norm_eq, Preadditive.sum_comp]
    simp only [pw_succ'] at h
    exact (add_right_cancel h).symm

/-- Cancellation of a homomorphism that is a monomorphism of schemes. -/
private theorem cancel_mono' {X Y Z : CommGroupScheme S} (m : Y ⟶ Z)
    [Mono (CommGroupScheme.groupHom m).hom.hom] {f g : X ⟶ Y} (h : f ≫ m = g ≫ m) : f = g := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact (cancel_mono (CommGroupScheme.groupHom m).hom.hom).1
    (congrArg (fun x => (CommGroupScheme.groupHom x).hom.hom) h)

/-- Cancellation of a homomorphism that is an epimorphism of group schemes. -/
private theorem cancel_epi' {X Y Z : CommGroupScheme S} (e : X ⟶ Y)
    [Epi (CommGroupScheme.groupHom e)] {f g : Y ⟶ Z} (h : e ≫ f = e ≫ g) : f = g := by
  apply Additive.toMul.injective
  exact (cancel_epi (CommGroupScheme.groupHom e)).1 (congrArg Additive.toMul h)

/-- The formal identities between the norm, the fixed inclusion, the quotient and
the descended map. -/
private theorem formal (α : Aut T.toGrp) (n : ℕ) (w : W ⟶ T) (q : T ⟶ U) (r : U ⟶ W)
    (N'' : T ⟶ W) [Mono (CommGroupScheme.groupHom w).hom.hom]
    [Epi (CommGroupScheme.groupHom q)]
    (hw : w ≫ aut α = w) (hq : aut α ≫ q = q)
    (hN : N'' ≫ w = diagramTorusNorm α n) (hr : q ≫ r = N'') :
    q ≫ r ≫ w = diagramTorusNorm α n ∧ (w ≫ q) ≫ r = n • 𝟙 W ∧
      r ≫ w ≫ q = n • 𝟙 U := by
  have hwi (i : ℕ) : w ≫ pw α i = w := by
    induction i with
    | zero => rw [pw_zero, Category.comp_id]
    | succ i ih => rw [pw_succ', ← Category.assoc, ih, hw]
  have hqi (i : ℕ) : pw α i ≫ q = q := by
    induction i with
    | zero => rw [pw_zero, Category.id_comp]
    | succ i ih => rw [pw_succ, Category.assoc, ih, hq]
  have hwN : w ≫ diagramTorusNorm α n = n • w := by
    rw [norm_eq, Preadditive.comp_sum]
    simp only [hwi, Finset.sum_const, Finset.card_range]
  have hNq : diagramTorusNorm α n ≫ q = n • q := by
    rw [norm_eq, Preadditive.sum_comp]
    simp only [hqi, Finset.sum_const, Finset.card_range]
  refine ⟨by rw [← Category.assoc, hr, hN], ?_, ?_⟩
  · apply cancel_mono' w
    rw [Category.assoc, Category.assoc, ← Category.assoc q, hr, hN, hwN,
      Preadditive.nsmul_comp, Category.id_comp]
  · apply cancel_epi' q
    rw [← Category.assoc, hr, ← Category.assoc, hN, hNq, Preadditive.comp_nsmul,
      Category.comp_id]

end Formal

section LieMaps

variable {F : Type u} [Field F]
  {X Y Z : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom X.toGrp.X.hom] [IsAffineHom Y.toGrp.X.hom] [IsAffineHom Z.toGrp.X.hom]

/-- Differentiation as an additive map on homomorphisms of commutative groups. -/
private def lieHom (X Y : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom X.toGrp.X.hom] [IsAffineHom Y.toGrp.X.hom] :
    (X ⟶ Y) →+ (Additive (lieKernel X.toGrp F) →ₗ[F] Additive (lieKernel Y.toGrp F)) where
  toFun f := Lie.targetMapLinear (CommGroupScheme.groupHom f) F
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    exact MonObj.comp_one _
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    exact MonObj.comp_mul _ _ _

private theorem lieHom_apply (f : X ⟶ Y) :
    lieHom X Y f = Lie.targetMapLinear (CommGroupScheme.groupHom f) F := rfl

private theorem lie_comp {G H K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
    (f : G ⟶ H) (g : H ⟶ K) :
    Lie.targetMapLinear (f ≫ g) F = (Lie.targetMapLinear g F).comp (Lie.targetMapLinear f F) := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

private theorem lie_id :
    Lie.targetMapLinear (CommGroupScheme.groupHom (𝟙 X)) F = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id _

private theorem lie_nsmul_id (n : ℕ) :
    Lie.targetMapLinear (CommGroupScheme.groupHom (n • 𝟙 X)) F = (n : F) • LinearMap.id := by
  rw [← lieHom_apply, map_nsmul, lieHom_apply, lie_id, Nat.cast_smul_eq_nsmul]

end LieMaps

section Fixed

variable {K : Type u} [Field K] {G D : GroupScheme (Spec (CommRingCat.of K))}

/-- The neutral fixed inclusion is fixed by the automorphism. -/
private theorem fixed_comp {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i) :
    i ≫ α.asIso.hom = i := by
  obtain ⟨-, C, f, j, hf, -, hjf⟩ := hi
  have hmem : f.hom.hom ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier C.X := by
    rw [← hf.2, SubgroupFunctor.mem_range]
    exact ⟨𝟙 _, Category.id_comp _⟩
  have hfα : f ≫ α.asIso.hom = f :=
    Grp.hom_ext _ _ ((mem_endomorphismFixedSubgroup _ _).1 hmem)
  rw [← hjf, Category.assoc, hfα]

/-- The neutral fixed inclusion is a monomorphism of schemes over the base. -/
private theorem mono_of_connectedFixed {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i) :
    Mono i.hom.hom := by
  obtain ⟨-, C, f, j, hf, hj, hjf⟩ := hi
  have : Mono f.hom.hom := hf.1
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  rw [← hjf, Grp.comp_hom_hom]
  infer_instance

/-- A homomorphism from a connected group that is fixed by the automorphism factors
through the neutral fixed group. -/
private theorem factor [CharZero K] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i)
    {P : GroupScheme (Spec (CommRingCat.of K))} [ConnectedSpace P.X.left]
    (g : P ⟶ G) (hg : g ≫ α.asIso.hom = g) : ∃ g' : P ⟶ D, g' ≫ i = g := by
  have hmono : Mono i.hom.hom := mono_of_connectedFixed hi
  obtain ⟨hD, C, f, j, hf, hj, hjf⟩ := hi
  obtain ⟨H, h, hh, -, hHs, hHa⟩ := exists_smooth_fixed α.asIso
  have hfH : (endomorphismFixedSubgroup α.asIso.hom) ≤
      (endomorphismFixedSubgroup α.asIso.hom).comap (𝟙 G) := by
    intro T x hx
    simpa using hx
  let r : C ⟶ H := hf.restrictionHom hh (𝟙 G) hfH
  let r' : H ⟶ C := hh.restrictionHom hf (𝟙 G) hfH
  have hr : r ≫ h = f := by
    simpa using hf.restrictionHom_comp hh (𝟙 G) hfH
  have hr' : r' ≫ f = h := by
    simpa using hh.restrictionHom_comp hf (𝟙 G) hfH
  have hmono_f : Mono f.hom.hom := hf.1
  have hmono_h : Mono h.hom.hom := hh.1
  have hrr' : r ≫ r' = 𝟙 C := by
    apply Grp.hom_ext
    apply (cancel_mono f.hom.hom).1
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, hr', hr, Category.id_comp]
  have hr'r : r' ≫ r = 𝟙 H := by
    apply Grp.hom_ext
    apply (cancel_mono h.hom.hom).1
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, hr, hr', Category.id_comp]
  let e : C ≅ H := ⟨r, r', hrr', hr'r⟩
  have : IsIso r.hom.hom.left := by
    change IsIso ((Grp.forget _ ⋙ Over.forget _).mapIso e).hom
    infer_instance
  let jH : D ⟶ H := j ≫ r
  have : IsOpenImmersion jH.hom.hom.left := by
    change IsOpenImmersion (j.hom.hom.left ≫ r.hom.hom.left)
    infer_instance
  have : IsClosedImmersion jH.hom.hom.left := isClosedImmersion_of_isOpenImmersion_of_field jH
  have hrange := IdentityComponent.range_eq_identitySet H jH
  have hgmem : g.hom.hom ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier P.X :=
    (mem_endomorphismFixedSubgroup _ g.hom.hom).2 (by rw [← Grp.comp_hom_hom, hg])
  rw [← hh.2, SubgroupFunctor.mem_range] at hgmem
  obtain ⟨g', hg'⟩ := hgmem
  have ha' : η[P.X] ≫ g' = η[H.X] := by
    apply (cancel_mono h.hom.hom).1
    rw [Category.assoc, hg', IsMonHom.one_hom, IsMonHom.one_hom]
  have hsub := IdentityComponent.range_subset_identitySet H g' η[P.X] ha'
  rw [← hrange] at hsub
  let l := FiniteEtaleImage.liftOver jH.hom.hom g' hsub
  have hfac : l ≫ jH.hom.hom = g' := FiniteEtaleImage.liftOver_fac jH.hom.hom g' hsub
  have hi' : i.hom.hom = jH.hom.hom ≫ h.hom.hom := by
    rw [← hjf, ← hr, ← Category.assoc, Grp.comp_hom_hom]
  have hl : l ≫ i.hom.hom = g.hom.hom := by
    rw [hi', ← Category.assoc, hfac, hg']
  have : IsMonHom l :=
    { one_hom := by
        apply (cancel_mono i.hom.hom).1
        rw [Category.assoc, hl, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono i.hom.hom).1
        rw [Category.assoc, hl, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          tensorHom_comp_tensorHom_assoc, hl] }
  exact ⟨Grp.homMk l, Grp.hom_ext _ _ hl⟩

end Fixed

section Split

variable {K : Type u} [Field K] {A C : CommGroupScheme (Spec (CommRingCat.of K))}

private abbrev pts (f : A ⟶ C) := rationalPoints.map (CommGroupScheme.groupHom f)

private theorem zero_of_points [Infinite K] (hA : IsSplitTorus A.toGrp)
    (hC : IsSplitTorus C.toGrp) {f : A ⟶ C} (hf : ∀ x, pts f x = 1) : f = 0 := by
  have : IsAffine C.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hC.isTorus
  apply Additive.toMul.injective
  apply Grp.hom_ext
  refine hA.hom_ext_kpoints fun x => ?_
  exact (hf x).trans (comp_groupHom_zero x).symm

private theorem difference (a : A ⟶ A) (x : rationalPoints A.toGrp) :
    pts (𝟙 A - a) x = x * (pts a x)⁻¹ := by
  have h := (congrArg Additive.toMul ((evalPoint x).map_sub (𝟙 A) a)).trans
    (div_eq_mul_inv _ _)
  change pts (𝟙 A - a) x = (x ≫ 𝟙 A.X) * (pts a x)⁻¹ at h
  rwa [Category.comp_id] at h

/-- Over an algebraically closed field of characteristic zero, suppose `d` maps the
rational points of `A` onto those of `ker q`. If `N` kills the image of `d`, then
`N` kills the scheme kernel of `q`. -/
private theorem kernel_comp_eq_zero [IsAlgClosed K] [CharZero K] (hA : IsSplitTorus A.toGrp)
    (hC : IsSplitTorus C.toGrp) (q : A ⟶ C) (d N : A ⟶ A) (hz : d ≫ q = 0)
    (hdN : d ≫ N = 0) (hk : ∀ x, pts q x = 1 → ∃ y, x = pts d y) :
    CommGroupScheme.kernelι q ≫ N = 0 := by
  let f := CommGroupScheme.groupHom q
  have : IsAffineHom A.toGrp.X.hom := hA.isConnectedReductive.isAffineHom
  have : IsAffineHom C.toGrp.X.hom := hC.isConnectedReductive.isAffineHom
  have : Smooth A.toGrp.X.hom := hA.isConnectedReductive.smooth
  have : Smooth C.toGrp.X.hom := hC.isConnectedReductive.smooth
  have : IsAffineHom (GroupScheme.kernel f).X.hom := by
    rw [← Over.w (GroupScheme.kernelι f).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (GroupScheme.kernel f).X.hom := by
    rw [← Over.w (GroupScheme.kernelι f).hom.hom]
    infer_instance
  have : Smooth (GroupScheme.kernel f).X.hom := affineCartierSmooth K _ inferInstance inferInstance
  have : IsReduced (GroupScheme.kernel f).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (GroupScheme.kernel f).X.hom
  let j := CommGroupScheme.kernelLift q d hz
  have hj : Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom j)) := by
    intro t
    obtain ⟨x, hx⟩ := hk (t ≫ (GroupScheme.kernelι f).hom.hom) (kernelPointsEquiv f _ t).property
    refine ⟨x, ?_⟩
    apply (cancel_mono (GroupScheme.kernelι f).hom.hom).mp
    change (x ≫ (CommGroupScheme.groupHom j).hom.hom) ≫
      (CommGroupScheme.groupHom (CommGroupScheme.kernelι q)).hom.hom = _
    rw [← comp_groupHom_comp, show j ≫ CommGroupScheme.kernelι q = d from
      CommGroupScheme.kernelLift_ι q d hz]
    exact hx.symm
  have hu := Langlands.Geometry.Building.surjective_of_surjective_rationalPoints
    (CommGroupScheme.groupHom j) hj
  have hjN : j ≫ (CommGroupScheme.kernelι q ≫ N) = j ≫ 0 := by
    rw [← Category.assoc, CommGroupScheme.kernelLift_ι, hdN, comp_zero]
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated A.toGrp.X.hom (by rw [Over.w, Over.w])
    (CommGroupScheme.groupHom j).hom.hom.left
    (congrArg (fun x => (CommGroupScheme.groupHom x).hom.hom.left) hjN)

end Split

/-- The square comparing a homomorphism with its base change is Cartesian. -/
private theorem baseChange_isPullback {S S' : Scheme.{u}} (b : S' ⟶ S) {A B : GroupScheme S}
    (f : A ⟶ B) :
    IsPullback (pullback.fst A.X.hom b) ((GroupScheme.baseChange b).map f).hom.hom.left
      f.hom.hom.left (pullback.fst B.X.hom b) := by
  change IsPullback (pullback.fst A.X.hom b) ((Over.pullback b).map f.hom.hom).left
    f.hom.hom.left (pullback.fst B.X.hom b)
  have h : IsPullback (pullback.fst A.X.hom b)
      (((Over.pullback b).map f.hom.hom).left ≫ pullback.snd B.X.hom b)
      (f.hom.hom.left ≫ B.X.hom) b := by
    rw [show ((Over.pullback b).map f.hom.hom).left ≫
      pullback.snd B.X.hom b = pullback.snd A.X.hom b from
        ((Over.pullback b).map f.hom.hom).w, f.hom.hom.w]
    exact IsPullback.of_hasPullback A.X.hom b
  apply h.of_bot _ (IsPullback.of_hasPullback B.X.hom b)
  simp

open private Langlands.GroupScheme.TorusAnisotropicPart.torsionFree_characterLattice from
  Langlands.GroupScheme.Rational.TorusSplitQuotientIsogeny

private theorem nsmul_injective {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {n : ℕ}
    (hn : 0 < n) : Function.Injective (fun x : M => n • x) := by
  intro x y h
  have h' : (n : ℤ) • (x - y) = 0 := by
    rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right (by exact_mod_cast hn.ne')).1 h')

/-- Multiplication by a positive integer on a torus over a field is finite. -/
private theorem isFinite_nsmul {F : Type u} [Field F]
    {W : CommGroupScheme (Spec (CommRingCat.of F))} (hW : IsTorus W.toGrp) {n : ℕ} (hn : 0 < n) :
    IsFinite (CommGroupScheme.groupHom (n • 𝟙 W)).hom.hom.left := by
  let K := SeparableClosure F
  let b := algebraBaseMap F K
  let CB := CommGroupScheme.baseChange b
  have hB : IsSplitTorus (CB.obj W).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure W hW
  have hK : IsIsogeny (CommGroupScheme.groupHom (CB.map (n • 𝟙 W))) := by
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    refine splitTorusIsogenyOfLatticeMaps K _ _ _ hB hB ?_ ?_
    · have := Langlands.GroupScheme.TorusAnisotropicPart.torsionFree_characterLattice hB
      intro χ χ' h
      simp only [Preadditive.nsmul_comp, Category.id_comp] at h
      exact nsmul_injective hn h
    · have := hB.torsionFree_cocharacterLattice
      intro ν ν' h
      simp only [Preadditive.comp_nsmul, Category.comp_id] at h
      exact nsmul_injective hn h
  have : Surjective b := (fieldExtension_fpqc F K).1
  have : Flat b := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact b := (fieldExtension_fpqc F K).2.2
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst W.toGrp.X.hom b) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (baseChange_isPullback b (CommGroupScheme.groupHom (n • 𝟙 W))).flip hπ hK.1

end DiagramFixedIsogenyProof

set_option maxHeartbeats 2000000 in
open DiagramFixedIsogenyProof in
/-- The composite of the neutral fixed inclusion with the quotient is a central isogeny,
with inverse up to the period given by the descended norm. -/
theorem diagramFixedIsogeny : DiagramFixedIsogenyStatement.{u} := by
  intro F _ _ T U W _ _ _ hT hU hW α n hn hα w q hw hq
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth U.toGrp.X.hom := hU.smooth
  have : Smooth W.toGrp.X.hom := hW.smooth
  have : ConnectedSpace T.toGrp.X.left := hT.connectedSpace
  have : ConnectedSpace U.toGrp.X.left := hU.connectedSpace
  have : ConnectedSpace W.toGrp.X.left := hW.connectedSpace
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : IsAffine U.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hU
  have : IsAffine W.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hW
  -- commutative notation
  let a : T ⟶ T := aut α
  let N : T ⟶ T := diagramTorusNorm α n
  let wc : W ⟶ T := Additive.ofMul w
  let qc : T ⟶ U := Additive.ofMul q
  have hNa := comp_norm α n hα
  have : Mono (CommGroupScheme.groupHom wc).hom.hom := mono_of_connectedFixed hw
  have hwa : wc ≫ a = wc := congrArg Additive.ofMul (fixed_comp hw)
  -- the norm factors through the neutral fixed group
  obtain ⟨N'', hN''⟩ := factor hw (CommGroupScheme.groupHom N) (congrArg Additive.toMul hNa.2)
  let Nc : T ⟶ W := Additive.ofMul N''
  have hNc : Nc ≫ wc = N := congrArg Additive.ofMul hN''
  -- base change to the separable closure
  let K := SeparableClosure F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let b := algebraBaseMap F K
  let CB := CommGroupScheme.baseChange b
  have hA : IsSplitTorus (CB.obj T).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT
  have hC : IsSplitTorus (CB.obj U).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure U hU
  have : IsAffineHom (CB.obj T).toGrp.X.hom := hA.isConnectedReductive.isAffineHom
  have : IsAffineHom (CB.obj U).toGrp.X.hom := hC.isConnectedReductive.isAffineHom
  have : Smooth (CB.obj T).toGrp.X.hom := hA.isConnectedReductive.smooth
  have : Smooth (CB.obj U).toGrp.X.hom := hC.isConnectedReductive.smooth
  let aK := CB.map a
  let qK := CB.map qc
  let e : rationalPoints (CB.obj T).toGrp ≃* affinePoints T.toGrp (CommAlgCat.of F K) :=
    baseChangeCoeffEquiv F K T.toGrp
  let j : rationalPoints (CB.obj U).toGrp ≃* affinePoints U.toGrp (CommAlgCat.of F K) :=
    baseChangeCoeffEquiv F K U.toGrp
  have he (x : rationalPoints (CB.obj T).toGrp) :
      j (pts qK x) = affinePointsTarget T.toGrp q (CommAlgCat.of F K) (e x) :=
    baseChangeCoeffEquiv_map F K q x
  have hu (x : rationalPoints (CB.obj T).toGrp) :
      e (pts aK x) = affinePointsTarget T.toGrp α.asIso.hom (CommAlgCat.of F K) (e x) :=
    baseChangeCoeffEquiv_map F K α.asIso.hom x
  have hs : Function.Surjective (pts qK) := by
    intro y
    obtain ⟨x, hx⟩ := hq.1 (j y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, j.injective ((he v).trans hx)⟩
  have hk (x : rationalPoints (CB.obj T).toGrp) :
      pts qK x = 1 ↔ ∃ y, x = y * (pts aK y)⁻¹ := by
    have h := hq.2 (e x)
    rw [← he, map_eq_one_iff j j.injective] at h
    rw [h]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := e.surjective z
      exact ⟨y, e.injective (by rw [map_mul, map_inv, hu, hz])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by rw [map_mul, map_inv, hu]⟩
  -- the automorphism acts trivially on the quotient
  have hzK : (𝟙 _ - aK) ≫ qK = 0 := by
    apply zero_of_points hA hC
    intro x
    change x ≫ (CommGroupScheme.groupHom ((𝟙 _ - aK) ≫ qK)).hom.hom = 1
    rw [comp_groupHom_comp]
    exact (hk _).mpr ⟨x, difference aK x⟩
  have hz : (𝟙 T - a) ≫ qc = 0 := by
    apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective K
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hzK
  have haq : a ≫ qc = qc := by
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hz
    exact hz.symm
  -- the quotient is flat, surjective and of finite presentation
  have hsK : Surjective (CommGroupScheme.groupHom qK).hom.hom.left :=
    Langlands.Geometry.Building.surjective_of_surjective_rationalPoints _ hs
  have : Surjective b := (fieldExtension_fpqc F K).1
  have : Flat b := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact b := (fieldExtension_fpqc F K).2.2
  have : Surjective q.hom.hom.left := by
    have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
        (pullback.fst U.toGrp.X.hom b) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (baseChange_isPullback b q).flip hπ hsK
  have : Flat q.hom.hom.left := IsTorus.flat_of_surjective_hom hT hU q inferInstance
  have : IsLocallyNoetherian U.toGrp.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian U.toGrp.X.hom
  have : LocallyOfFiniteType q.hom.hom.left := by
    have : LocallyOfFiniteType (q.hom.hom.left ≫ U.toGrp.X.hom) := by
      rw [Over.w q.hom.hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ U.toGrp.X.hom
  have : LocallyOfFinitePresentation q.hom.hom.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have : Epi (CommGroupScheme.groupHom qc) := IsTorus.epi_of_surjective_hom hT hU q inferInstance
  -- the norm kills the scheme kernel of the quotient
  have hNK : (𝟙 _ - aK) ≫ CB.map N = 0 := by
    have h0 : (𝟙 T - a) ≫ N = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, hNa.1, sub_self]
    have := congrArg CB.map h0
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_sub,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at this
  have hkN : CommGroupScheme.kernelι qc ≫ N = 0 := by
    apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective K
    have hm : CB.map (CommGroupScheme.kernelι qc) ≫ qK = 0 := by
      rw [← CategoryTheory.Functor.map_comp, CommGroupScheme.kernelι_comp,
        CategoryTheory.Functor.map_zero]
    have hker : CommGroupScheme.kernelι qK ≫ CB.map N = 0 :=
      kernel_comp_eq_zero hA hC qK (𝟙 _ - aK) (CB.map N) hzK hNK (fun x hx => by
        obtain ⟨y, hy⟩ := (hk x).1 hx
        exact ⟨y, hy.trans (difference aK y).symm⟩)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_zero,
      ← CommGroupScheme.kernelLift_ι qK _ hm, Category.assoc, hker, comp_zero]
  have hkc : CommGroupScheme.kernelι qc ≫ Nc = 0 := by
    apply cancel_mono' wc
    rw [Category.assoc, hNc, hkN, zero_comp]
  have hk' : GroupScheme.kernelι q ≫ N'' = 0 := congrArg Additive.toMul hkc
  -- descent of the norm through the quotient
  let r := FppfHomDescent.hom q N'' hk'
  have hr : qc ≫ (Additive.ofMul r : U ⟶ W) = Nc :=
    congrArg Additive.ofMul (FppfHomDescent.fac q N'' hk')
  obtain ⟨hnorm, hleft, hright⟩ := formal α n wc qc (Additive.ofMul r) Nc hwa haq hNc hr
  -- the Lie algebras
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let dr := Lie.targetMapLinear r F
  let df := Lie.targetMapLinear (w ≫ q) F
  have h1 : dr.comp df = (n : F) • LinearMap.id := by
    rw [← lie_comp, show (w ≫ q) ≫ r = CommGroupScheme.groupHom (n • 𝟙 W) from
      congrArg Additive.toMul hleft, lie_nsmul_id]
  have h2 : df.comp dr = (n : F) • LinearMap.id := by
    rw [← lie_comp, show r ≫ w ≫ q = CommGroupScheme.groupHom (n • 𝟙 U) from
      congrArg Additive.toMul hright, lie_nsmul_id]
  let jL : Additive (lieKernel U.toGrp F) ≃ₗ[F] Additive (lieKernel W.toGrp F) :=
    LinearEquiv.ofLinearMap ((n : F)⁻¹ • dr) df
      (by rw [LinearMap.smul_comp, h1, smul_smul, inv_mul_cancel₀ hn0, one_smul])
      (by rw [LinearMap.comp_smul, h2, smul_smul, inv_mul_cancel₀ hn0, one_smul])
  have hinv (Y : Additive (lieKernel U.toGrp F)) : (n : F) • jL Y = dr Y := by
    change (n : F) • ((n : F)⁻¹ • dr Y) = dr Y
    rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hNlie : Lie.targetMapLinear (CommGroupScheme.groupHom N) F =
      ∑ i ∈ Finset.range n, Lie.targetMapLinear (α ^ i).asIso.hom F := by
    rw [← lieHom_apply, show N = ∑ i ∈ Finset.range n, pw α i from norm_eq α n, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  -- the isogeny
  have hnW := isFinite_nsmul hW hn
  have hfin : IsFinite (w ≫ q).hom.hom.left := by
    have : IsFinite ((w ≫ q).hom.hom.left ≫ r.hom.hom.left) := by
      have h : (w ≫ q).hom.hom.left ≫ r.hom.hom.left =
          (CommGroupScheme.groupHom (n • 𝟙 W)).hom.hom.left :=
        congrArg (fun x => (CommGroupScheme.groupHom x).hom.hom.left) hleft
      rw [h]
      exact hnW
    exact IsFinite.of_comp _ r.hom.hom.left
  have hiso : IsCentralIsogeny (w ≫ q) :=
    { isIsogeny := isIsogeny_of_isFinite_of_finrank_eq (w ≫ q) (LinearEquiv.finrank_eq jL.symm)
      locallyOfFinitePresentation := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2
        inferInstance
      isCentral_kernelι := isCentral_to_commGroupScheme (H := W) _ }
  refine ⟨
    { isogeny := hiso
      r := r
      norm := congrArg Additive.toMul hnorm
      left := congrArg Additive.toMul hleft
      right := congrArg Additive.toMul hright
      j := jL
      forward := rfl
      inverse := hinv
      average := ?_ }⟩
  intro X
  rw [← map_smul, hinv, ← LinearMap.comp_apply (Lie.targetMapLinear w F) dr, ← lie_comp,
    ← LinearMap.comp_apply _ (Lie.targetMapLinear q F), ← lie_comp,
    show q ≫ r ≫ w = CommGroupScheme.groupHom N from congrArg Additive.toMul hnorm, hNlie,
    LinearMap.sum_apply]

end Langlands.Endoscopy.Weighted
