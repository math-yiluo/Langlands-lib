import Langlands.Stabilization.Spectral.GLTwoFamily
import Langlands.Stabilization.Spectral.PinnedDatum
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.Ordinary.GLTwo
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.CocharacterMaximalSplitTorusProof
import Langlands.GroupScheme.Rational.GeneralLinearCentralizer
import Langlands.GroupScheme.Rational.GeneralLinearStandardBlocksProof
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Rational.StandardLeviNormalizerQuotientProof
import Langlands.GroupScheme.Rational.GenericMinimalParabolicReduction
import Langlands.GroupScheme.Rational.NormalRadicalConjugacy
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints

/-! # The measured diagonal family over the rationals

This file proves `GLTwoFamilyStatement` from the measured Borels of `GLTwoBorelsProof`,
maximal split torus conjugacy and the normalizer of the diagonal subgroup of rational
`2 × 2` matrices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete GaloisPointComparison
  Langlands.GroupScheme.GeneralLinear GLTwoBorelsProof

universe u

namespace TwoFamily

local notation "k" => CommRingCat.of ℚ
local notation "S₀" => Spec (CommRingCat.of ℚ)
local notation "base" => Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))
local notation "H" => AdelicGroupPoints ℚ GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G
local notation "wt" => blockShapeWeight GLTwo.blocks
local notation "w" => GLTwoTransfer.exchange
local notation "L" => parabolicLeviRationalImage ℚ X.p X.l
local notation "T" => SubgroupFunctor.carrier (blockLevi (Fin 2) k wt) base
local notation "E" => rationalPointsEquiv 2 k

private def pr : rationalPoints GLTwo.G →* H :=
  (rational ℚ GLTwo.G).comp (rationalCoeffEquiv ℚ GLTwo.G).toMonoidHom

private theorem pr_inj : Function.Injective pr :=
  (rational_injective ℚ GLTwo.G).comp (rationalCoeffEquiv ℚ GLTwo.G).injective

private theorem pr_mem (g : rationalPoints GLTwo.G) : pr g ∈ Γ :=
  ⟨rationalCoeffEquiv ℚ GLTwo.G g, rfl⟩

private theorem pr_surj {d : H} (hd : d ∈ Γ) : ∃ g, pr g = d := by
  obtain ⟨x, rfl⟩ := hd
  obtain ⟨g, rfl⟩ := (rationalCoeffEquiv ℚ GLTwo.G).surjective x
  exact ⟨g, rfl⟩

private theorem pr_image {P M : GroupScheme S₀} [IsAffine P.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (p : P ⟶ GLTwo.G) (m : M ⟶ P) :
    ((SubgroupFunctor.range (m ≫ p)).carrier base).map pr = parabolicLeviRationalImage ℚ p m := by
  have h (x : rationalPoints M) : pr (rationalPoints.map (m ≫ p) x) =
      AdelicGroupPoints.map ℚ M GLTwo.G (m ≫ p) (rational ℚ M (rationalCoeffEquiv ℚ M x)) := by
    change rational ℚ GLTwo.G (rationalCoeffEquiv ℚ GLTwo.G (rationalPoints.map (m ≫ p) x)) = _
    rw [rationalCoeffEquiv_map]
    exact DFunLike.congr_fun (rational_naturality ℚ M (m ≫ p)) _
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨rationalCoeffEquiv ℚ M x, (h x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (rationalCoeffEquiv ℚ M).surjective y
    exact ⟨_, ⟨x, rfl⟩, h x⟩

private theorem pr_torus : (T).map pr = L := by
  rw [← pr_image, show X.l ≫ X.p = blockLeviHom (Fin 2) k wt from
    Langlands.Global.AdelicBlockEisensteinGeometry.blockLeviInclusion_comp ℚ GLTwo.blocks,
    (isRepresentedBy_blockLevi (Fin 2) k wt).2]

private theorem wt_inj : Function.Injective wt := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wt_zero, wt_one]

private theorem mem_torus (g : rationalPoints GLTwo.G) :
    g ∈ T ↔ E g ∈ Langlands.TraceFormula.Ordinary.GLTwo.torus ℚ := by
  rw [Langlands.TraceFormula.Ordinary.GLTwo.mem_torus]
  change _ ↔ (E g : Matrix (Fin 2) (Fin 2) ℚ).IsDiag
  rw [← mem_blockLeviSubgroup_iff_isDiag_of_injective wt_inj]
  exact (glRingEquiv_mem_blockLeviSubgroup_iff wt (globalSectionsEquiv k)).symm

private theorem exchange_matrix : E GLTwo.w = Langlands.TraceFormula.Ordinary.GLTwo.w ℚ := by
  change glRingEquiv (globalSectionsEquiv k) (pointsEquiv (Fin 2) k base
    ((pointsEquiv (Fin 2) k base).symm _)) = _
  rw [MulEquiv.apply_symm_apply, glRingEquiv_eq_map, map_permGL]
  rfl

private theorem exchange_out : w ∉ L := by
  change pr GLTwo.w ∉ _
  rw [← pr_torus, Subgroup.mem_map_iff_mem pr_inj, mem_torus, exchange_matrix]
  exact Langlands.TraceFormula.Ordinary.GLTwo.w_not_mem ℚ

private theorem cases_normalizer (d : H) (hd : d ∈ rationalNormalizer Γ L) :
    d ∈ L ∨ d * (w)⁻¹ ∈ L := by
  obtain ⟨g, rfl⟩ := pr_surj hd.2
  have h (y) (hy : y ∈ Langlands.TraceFormula.Ordinary.GLTwo.torus ℚ) :
      E g * y * (E g)⁻¹ ∈ Langlands.TraceFormula.Ordinary.GLTwo.torus ℚ := by
    obtain ⟨x, rfl⟩ := (E).surjective y
    rw [← map_inv, ← map_mul, ← map_mul, ← mem_torus, ← Subgroup.mem_map_iff_mem pr_inj,
      pr_torus, map_mul, map_mul, map_inv]
    apply (hd.1 (pr x)).mp
    change pr x ∈ L
    rw [← pr_torus, Subgroup.mem_map_iff_mem pr_inj, mem_torus]
    exact hy
  change pr g ∈ L ∨ pr g * (pr GLTwo.w)⁻¹ ∈ L
  rw [← pr_torus, ← map_inv, ← map_mul, Subgroup.mem_map_iff_mem pr_inj,
    Subgroup.mem_map_iff_mem pr_inj, mem_torus, mem_torus, map_mul, map_inv, exchange_matrix]
  exact Langlands.TraceFormula.Ordinary.GLTwo.normalizer_cases ℚ _ h

private theorem pr_conj (g x : rationalPoints GLTwo.G) :
    pr (g * x * g⁻¹) = (MulAut.conj (pr g)).toMonoidHom (pr x) := by
  rw [map_mul, map_mul, map_inv]
  rfl

private theorem cover {P M : GroupScheme S₀} [IsAffine P.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (p : P ⟶ GLTwo.G) (m : M ⟶ P)
    (hp : IsParabolicSubgroup p) (hm : IsRationalLeviSubgroup m)
    (hne : parabolicLeviRationalImage ℚ p m ≠ Γ) :
    ∃ g ∈ Γ, (parabolicLeviRationalImage ℚ p m).map (MulAut.conj g).toMonoidHom = L := by
  obtain ⟨ψ, _, hψ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical inductionData.hG hp hm
  obtain ⟨D, i, ν, hi, rfl⟩ := cocharacterMaximalSplitTorus ℚ GLTwo.G ψ
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy ℚ GLTwo.G inductionData.hG).1
    _ _ i (diagonalTorus (Fin 2) k) hi (isMaximalSplitTorus_diagonalTorus ℚ)
  let ζ := ν ≫ Additive.ofMul e.hom
  let a := cocharacterCoordEquiv (Fin 2) ℚ ζ
  have heq : SubgroupFunctor.range (m ≫ p) =
      (blockLevi (Fin 2) k a).comap (GLTwo.G.innerIso g).hom := by
    rw [hψ, Dynamic.centralizer_eq_comap_of_iso _ (GLTwo.G.innerIso g), Category.assoc,
      he, ← Category.assoc, ← centralizer_diagonalCocharacter, ← cocharacter_comp_diagonalTorus_eq ℚ ζ]
    rfl
  have hiff (x : rationalPoints GLTwo.G) :
      x ∈ (SubgroupFunctor.range (m ≫ p)).carrier base ↔
        g * x * g⁻¹ ∈ (blockLevi (Fin 2) k a).carrier base := by
    rw [heq, ← StandardLeviNormalizerQuotient.comp_innerIso_hom_base]
    rfl
  have ha : Function.Injective a := by
    by_contra h
    have he : a 0 = a 1 := by
      by_contra hne'
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne' hij).elim
      · exact (hne' hij.symm).elim
      · rfl
    apply hne
    rw [← pr_image p m]
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact pr_mem x
    · intro d hd
      obtain ⟨x, rfl⟩ := pr_surj hd
      refine ⟨x, (hiff x).mpr ?_, rfl⟩
      intro i j hij
      exact (hij (by fin_cases i <;> fin_cases j <;> simp [he])).elim
  have ht (x : rationalPoints GLTwo.G) :
      x ∈ (SubgroupFunctor.range (m ≫ p)).carrier base ↔ g * x * g⁻¹ ∈ T := by
    rw [hiff, mem_blockLevi_iff_isDiag_of_injective ha,
      mem_blockLevi_iff_isDiag_of_injective wt_inj]
  refine ⟨pr g, pr_mem g, ?_⟩
  rw [← pr_image p m, ← pr_torus]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (ht x).mp hx, pr_conj g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨g⁻¹ * x * g, (ht _).mpr ?_, rfl⟩, ?_⟩
    · rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]
    · exact (pr_conj g (g⁻¹ * x * g)).symm.trans (congrArg pr (by group))

private theorem transport_one (θ : H ≃* H)
    (hθ : θ = MulEquiv.refl _ ∨ θ = GLTwoTransfer.pinned) :
    LeviHeight.IsGeometricTwist θ ∧ 1 ∈ twistedNormalizer Γ L θ ∧
      Nonempty (X.Transport X (adjoint θ 1)) ∧ Nonempty (X.Transport Y (adjoint θ w)) := by
  have hX := compatible.symm.trans compatible
  rcases hθ with rfl | rfl
  · refine ⟨⟨⟨Iso.refl _, fun x => (Category.comp_id _).symm⟩, 1, one_pos,
      fun x _ => rfl⟩, mem_twistedNormalizer_iff.mpr ⟨(Γ).one_mem, fun x => by simp⟩,
      ⟨⟨hX, Iso.refl _, Iso.refl _, Iso.refl _, Iso.refl _, ?_, by simp, by simp, by simp⟩⟩,
      ⟨⟨compatible, _, ordinary.parabolic, ordinary.levi, ordinary.radical,
        glTwoTransfer.2.1.2.1, ordinary.embedding, ordinary.onLevi, ordinary.onRadical⟩⟩⟩
    intro x
    rw [adjoint_apply, MulEquiv.refl_apply, one_mul, inv_one, mul_one]
    change x ≫ 𝟙 GLTwo.G.X = x
    exact Category.comp_id x
  · have sq (x : H) : GLTwoTransfer.pinned (GLTwoTransfer.pinned x) = x :=
      Pinned.theta_sq ℚ 2 x
    have stable (x : H) (hx : x ∈ L) : GLTwoTransfer.pinned x ∈ L := by
      rw [← pr_torus] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨_, mem_levi_θ base y hy, ?_⟩
      change rational ℚ GLTwo.G (rationalCoeffEquiv ℚ GLTwo.G
        (rationalPoints.map GLTwo.θ.hom y)) = _
      rw [rationalCoeffEquiv_map]
      exact DFunLike.congr_fun (rational_naturality ℚ GLTwo.G GLTwo.θ.hom) _
    refine ⟨⟨⟨GLTwo.θ, fun _ => rfl⟩, 2, two_pos, fun x _ => sq x⟩,
      mem_twistedNormalizer_iff.mpr ⟨(Γ).one_mem, ?_⟩,
      ⟨⟨hX, GLTwo.θ, θB, θM, θU, ?_, θB_comp.symm, onLevi_θ, onRadical_θ⟩⟩,
      ⟨⟨compatible, _, pinned.parabolic, pinned.levi, pinned.radical,
        glTwoTransfer.2.2.2.1, pinned.embedding, pinned.onLevi, pinned.onRadical⟩⟩⟩
    · intro x
      rw [one_mul, inv_one, mul_one]
      exact ⟨stable x, fun h => (sq x) ▸ stable _ h⟩
    · intro x
      rw [adjoint_apply, one_mul, inv_one, mul_one]
      rfl

private theorem adjust {θ : H ≃* H} {d : H} {Z : InducingParabolic inductionData GLTwo.M}
    (t : X.Transport Z (adjoint θ d)) {r : H} (hr : r ∈ L) :
    Nonempty (X.Transport Z (adjoint θ (r * d))) := by
  have hm : r ∈ parabolicLeviRationalImage ℚ Z.p Z.l := by
    unfold parabolicLeviRationalImage
    rw [t.compatible.levi]
    exact hr
  rw [← pr_image] at hm
  obtain ⟨y, hy, hy'⟩ := hm
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hy
  change base ⟶ GLTwo.M.X at m
  change m ≫ (Z.l ≫ Z.p).hom.hom = y at hm
  rw [Grp.comp_hom_hom, ← Category.assoc] at hm
  subst y
  subst r
  let p := m ≫ Z.l.hom.hom
  let z := p ≫ Z.p.hom.hom
  let a := Z.P.innerIso p
  let b := GLTwo.G.innerIso z
  have hu := (Z.hUR.comp_iso a).1
  have hv := Z.hUR.1
  let v := hu.isClosedSubgroup.sourceIsoOfRangeEq hv.isClosedSubgroup (hu.range_eq hv)
  refine ⟨⟨t.compatible, t.ambient ≪≫ b, t.parabolic ≪≫ a, t.levi ≪≫ GLTwo.M.innerIso m,
    t.radical ≪≫ v, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [Iso.trans_hom, map_comp_apply_of_hom, t.adelic]
    change AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.G.innerIso z).hom _ = _
    rw [AdelicGroupPoints.map_innerIso_hom]
    change pr z * (d * θ x * d⁻¹) * (pr z)⁻¹ = pr z * d * θ x * (pr z * d)⁻¹
    group
  · rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, t.mapP, Category.assoc,
      Category.assoc, show a.hom ≫ Z.p = Z.p ≫ b.hom from innerIso_hom_comp_groupHom Z.p p]
  · rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, t.mapM, Category.assoc,
      Category.assoc, show (GLTwo.M.innerIso m).hom ≫ Z.l = Z.l ≫ a.hom from
        innerIso_hom_comp_groupHom Z.l m]
  · have he : v.hom ≫ Z.iU = Z.iU ≫ a.hom :=
      hu.isClosedSubgroup.sourceIsoOfRangeEq_hom_comp hv.isClosedSubgroup (hu.range_eq hv)
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, t.mapU, Category.assoc,
      Category.assoc, he]

private theorem targets (θ : H ≃* H)
    (hθ : θ = MulEquiv.refl _ ∨ θ = GLTwoTransfer.pinned)
    (d : H) (hd : d ∈ twistedNormalizer Γ L θ) :
    ∃ Z : InducingParabolic inductionData GLTwo.M, Nonempty (X.Transport Z (adjoint θ d)) := by
  obtain ⟨_, h1, ⟨t⟩, ⟨v⟩⟩ := transport_one θ hθ
  have hn := mul_inv_mem_rationalNormalizer h1 hd
  rw [inv_one, mul_one] at hn
  rcases cases_normalizer d hn with h | h
  · exact ⟨X, by simpa only [mul_one] using adjust t h⟩
  · exact ⟨Y, by simpa only [show d * (w)⁻¹ * w = d by group] using adjust v h⟩

private theorem radical_norm :
    parabolicUnipotentImage ℚ X.p X.iU ≤ normOneSubgroup ℚ GLTwo.G := by
  rintro _ ⟨u, rfl⟩
  apply (characterLog_eq_zero_iff ℚ GLTwo.G _).mp
  change characterLog ℚ GLTwo.G (map ℚ X.U GLTwo.G (X.iU ≫ X.p) u) = 0
  rw [characterLog_map, characterLog_eq_zero_of_isUnipotent
    X.hUR.isGeometricUnipotentRadical.2.2.2.1, map_zero]

private theorem proper : L ≠ Γ := by
  intro he
  exact exchange_out (he.symm ▸ pr_mem GLTwo.w)

private def family {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] (B : Datum inductionData.hG A) (hω : B.ω = 1)
    (hθ : B.θ = MulEquiv.refl _ ∨ B.θ = GLTwoTransfer.pinned) :
    ProperFamily inductionData B Unit := by
  let Z (d : twistedNormalizer Γ L B.θ) := (targets B.θ hθ d d.property).choose
  let t (d : twistedNormalizer Γ L B.θ) : X.Transport (Z d) (adjoint B.θ d) :=
    Classical.choice (targets B.θ hθ d d.property).choose_spec
  refine {
    geometric := (transport_one B.θ hθ).1
    continuous := by rw [hω]; exact continuous_const
    rational := by intros; rw [hω]; rfl
    M := fun _ => GLTwo.M
    P := fun _ => X
    proper := fun _ => proper
    covers := ?_
    Q := fun i => Z i.2.val.out
    transport := fun i => t i.2.val.out
    conjugate := ?_
    normOne := fun _ => sup_le ((LeviHeight.parabolicLeviRationalImage_le X).trans
      (rationalSubgroup_le_normOneSubgroup ℚ GLTwo.G)) radical_norm
    trivial := by intros; rw [hω]; rfl }
  · intro P M _ _ _ p m hp hm hne
    exact ⟨(), cover p m hp hm hne, fun _ _ => Subsingleton.elim _ _⟩
  · intro i
    ext x
    obtain ⟨y, rfl⟩ := (adjoint B.θ i.2.rep).surjective x
    exact (TransferSquare.radical_mem (t i.2.val.out) y).trans
      (Subgroup.mem_map_iff_mem (adjoint B.θ i.2.rep).injective).symm

end TwoFamily

open TwoFamily in
/-- The measured Borels of `GLTwoBorelsProof` carry the proper family with the diagonal
Levi for the identity and the pinned automorphism. -/
theorem glTwoFamily : GLTwoFamilyStatement.{u} := by
  let b : GLTwoBorels := {
    D := inductionData
    compact := rfl
    X := X
    Y := Y
    upper := Iso.refl _
    upperMap := (Category.id_comp _).symm
    diagonal := Langlands.Global.AdelicBlockEisensteinGeometry.blockLeviInclusion_comp ℚ GLTwo.blocks
    compatible := compatible
    ordinary := ordinary
    pinned := pinned }
  refine ⟨b, TwoFamily.proper, exchange_out, cases_normalizer, ?_⟩
  intro A _ _ _ B hω hθ
  exact ⟨family B hω hθ, rfl, rfl⟩

end Langlands.Stabilization.Spectral
