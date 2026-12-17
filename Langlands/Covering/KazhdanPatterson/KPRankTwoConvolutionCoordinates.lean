import Langlands.Covering.KazhdanPatterson.KPRankTwoSharedScattering
import Langlands.Global.EisensteinEvaluationMatrix
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
open Langlands.Global.InducedInnerProductIntegrable
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
open scoped Classical TensorProduct
set_option quotPrecheck false
local notation "Tw" => TwistedInducedForm hG hi J hK rho hs hc

/-- Coordinates in a finite-dimensional span of functions can be recovered
by a fixed matrix applied to a fixed list of evaluations. The basis vectors
can all be taken from the generating set. -/
theorem exists_evaluationCoordinates {X : Type*} (S : Set (X → ℂ))
    (h : FiniteDimensional ℂ (Submodule.span ℂ S)) :
    ∃ (m : ℕ) (v : Fin m → X → ℂ) (x : Fin m → X) (a : Fin m → Fin m → ℂ),
      (∀ r, v r ∈ S) ∧ ∀ u ∈ S, u = fun g => ∑ r, (∑ s, u (x s) * a r s) * v r g := by
  let V := Submodule.span ℂ S
  let m := Module.finrank ℂ V
  obtain ⟨v,hv,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let B := Module.Basis.span hind
  let T := LinearEquiv.ofEq _ _ hspan
  let C := T.symm.trans B.equivFun
  obtain ⟨x,E,hE⟩ := EisensteinJet.exists_evaluationEquiv V.subtype V.injective_subtype
  let L := E.symm.trans C
  let e := Pi.basisFun ℂ (Fin m)
  refine ⟨m, v, x, fun r s => L (e s) r, hv, ?_⟩
  intro u hu
  let y : V := ⟨u, Submodule.subset_span hu⟩
  have hy (r : Fin m) : (∑ s, u (x s) * L (e s) r) = C y r := by
    have he (s : Fin m) : e.repr (E y) s = u (x s) := (Pi.basisFun_repr _ _ _ _).trans (hE y s)
    have hh := congrArg (fun z => L z r) (e.sum_repr (E y))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he] at hh
    exact hh.trans (by simp [L]; rfl)
  have hsum : (fun r : Fin m => ∑ s, u (x s) * L (e s) r) = C y := funext hy
  change u = fun g => ∑ r, (fun r : Fin m => ∑ s, u (x s) * L (e s) r) r * v r g
  rw [hsum]
  funext g
  have heq := congrArg (fun z : Submodule.span ℂ (range v) => z.val g)
    (B.sum_equivFun (T.symm y))
  simpa [B, C, T, y, smul_eq_mul, Finset.sum_apply] using heq.symm

/-- The family of inducing sections after the given characters have been removed. -/
def untwistedConvolution {Idx : Type*} (φ : Idx → H → ℂ) (f : C_c(H, ℂ))
    (ω : Idx → H →* ℂˣ) (p : Idx × Λ) : H → ℂ :=
  characterMultiple (ω p.1)⁻¹ ((hK J).inducedConvolution p.2 f (φ p.1))

/-- After removing the character, all the convolutions admit one expansion
in fixed twisted inducing forms as soon as their joint span is finite.
Each coefficient uses only a finite list of point values. -/
theorem exists_convolutionCoordinates {Idx : Type*} {φ : Idx → H → ℂ} {f : C_c(H, ℂ)}
    {B : Idx → Λ → H → ℂ}
    (A : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) f (B j))
    {ω : Idx → H →* ℂˣ} (hω : ∀ j, IsAutomorphicTwist (ω j))
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (range (untwistedConvolution hG hi J hK φ f ω)))) :
    ∃ (m : ℕ) (v : Fin m → H → ℂ) (x : Fin m → H) (a : Fin m → Fin m → ℂ)
      (b : Idx → Fin m → Λ → ℂ), (∀ r, Tw (v r)) ∧
      (∀ j r lam, b j r lam = ∑ s, characterMultiple (ω j)⁻¹
        ((hK J).inducedConvolution lam f (φ j)) (x s) * a r s) ∧
      (∀ j r, IsMeromorphicInCoordinatesOn (b j r) univ) ∧
      ∀ j lam, (hK J).inducedConvolution lam f (φ j) =
        characterMultiple (ω j) (fun g => ∑ r, b j r lam * v r g) := by
  let u (p : Idx × Λ) := characterMultiple (ω p.1)⁻¹ ((hK J).inducedConvolution p.2 f (φ p.1))
  obtain ⟨m,v,x,a,hv,hu⟩ := exists_evaluationCoordinates (range u) hfin
  refine ⟨m,v,x,a,fun j r lam => ∑ s, u (j,lam) (x s) * a r s, ?_,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro r
    obtain ⟨⟨j,lam⟩,he⟩ := hv r
    exact ⟨(ω j)⁻¹, _, (hω j).inv,
      StandardExpansion.convolution_sq hG hi D J hK rho hs hc proj (A j) lam, he.symm⟩
  · intro j r
    have : FiniteDimensional ℂ Λ := ((A j).hE 1).1
    apply isMeromorphicInCoordinatesOn_sum' (X := Λ) Finset.univ isOpenDenseInCoordinates_univ
    intro s _
    simp only [u, characterMultiple, (A j).hconv, Finset.mul_sum, Finset.sum_mul]
    apply isMeromorphicInCoordinatesOn_sum' (X := Λ) Finset.univ isOpenDenseInCoordinates_univ
    intro k _
    simp only [mul_left_comm (↑((ω j)⁻¹ (x s)) : ℂ), mul_assoc]
    exact ((A j).hb k).mul_const' isOpenDenseInCoordinates_univ _
  · intro j lam
    rw [← hu _ (mem_range_self (f := u) (j,lam))]
    funext g
    simp only [u, characterMultiple, MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]

end Langlands.KazhdanPatterson.RankTwoMoments
