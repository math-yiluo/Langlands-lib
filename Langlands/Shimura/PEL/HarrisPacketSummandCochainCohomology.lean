import Langlands.Representation.Archimedean.SpecialUnitaryEqualCasimirCoboundariesProof
import Langlands.Shimura.PEL.HarrisPacketCoefficientCompactForm
import Langlands.Shimura.PEL.HarrisPacketSummandSkewness
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCochains

/-! # The vanishing differential for Harris packet summands -/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open LieAlgebra.SpecialLinear (sl)
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section Restriction

variable {G G' M : Type*} [LieRing G] [LieAlgebra ℂ G] [LieRing G'] [LieAlgebra ℂ G']
  [AddCommGroup M] [Module ℂ M]
  (π : G →ₗ⁅ℂ⁆ Module.End ℂ M) {k : LieSubalgebra ℂ G} {k' : LieSubalgebra ℂ G'}
  (j : G' →ₗ⁅ℂ⁆ G) (hj : ∀ X ∈ k', j X ∈ k)

include hj in
private theorem restrict_relativeCochain_mem {q : ℕ} {f : G [⋀^Fin q]→ₗ[ℂ] M}
    (hf : f ∈ relativeCochains π k q) :
    f.compLinearMap j.toLinearMap ∈ relativeCochains (π.comp j) k' q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hi => hf.1 (fun t => j (x t)) i (hj _ hi), ?_⟩
  intro X hX x
  simp only [AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap, LieHom.comp_apply]
  rw [hf.2 _ (hj _ hX)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← j.map_lie]
  exact congrArg f (Function.comp_update j x i ⁅X, x i⁆).symm

private theorem relativeDifferential_restrict {q : ℕ} (f : G [⋀^Fin q]→ₗ[ℂ] M)
    (x : Fin (q + 1) → G') :
    chevalleyEilenbergD (π.comp j) q (f.compLinearMap j.toLinearMap) x =
      chevalleyEilenbergD π q f (fun i => j (x i)) := by
  simp only [chevalleyEilenbergD_apply, chevalleyEilenbergDifferential_apply,
    LieHom.comp_apply, AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← j.map_lie]
  exact congrArg (fun y => (-1 : ℤ) ^ (i : ℕ) • f y)
    (Function.comp_update j (Fin.removeNth i x) t ⁅x t.castSucc, x i⁆)

include hj in
private theorem relativeDifferential_eq_zero_of_restrict
    (hlift : ∀ X, ∃ Y, X - j Y ∈ k)
    {q : ℕ} {f : G [⋀^Fin q]→ₗ[ℂ] M} (hf : f ∈ relativeCochains π k q)
    {π' : G' →ₗ⁅ℂ⁆ Module.End ℂ M} (hπ : π.comp j = π')
    (hz : ∀ g ∈ relativeCochains π' k' q, chevalleyEilenbergD π' q g = 0) :
    chevalleyEilenbergD π q f = 0 := by
  subst π'
  let g := chevalleyEilenbergD π q f
  have hg := chevalleyEilenbergD_mem_relativeCochains π k hf
  rw [mem_relativeCochains_iff] at hg
  have hd := hz _ (restrict_relativeCochain_mem π j hj hf)
  ext x
  change g x = 0
  choose y hy using fun i => hlift (x i)
  let z (i : Fin (q + 1)) := j (y i)
  have hreplace : ∀ s : Finset (Fin (q + 1)), g (s.piecewise x z) = g z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x i) (z i), AlternatingMap.map_update_add]
      have hzi : (s.piecewise x z) i = z i := Finset.piecewise_eq_of_notMem s x z hi
      rw [hg.1 _ i (by rw [Function.update_self]; exact hy i), zero_add, ← hzi,
        Function.update_eq_self, ih]
  calc
    g x = g z := by simpa using hreplace Finset.univ
    _ = chevalleyEilenbergD (π.comp j) q (f.compLinearMap j.toLinearMap) y :=
      (relativeDifferential_restrict π j f y).symm
    _ = 0 := by rw [hd, zero_apply]

end Restriction

section ZeroDifferential

variable {K G V : Type*} [Group K] [LieRing G] [LieAlgebra ℂ G]
  [AddCommGroup V] [Module ℂ V] (Q : HarishChandraPair K G)
  (κ : Representation ℂ K V) (π : G →ₗ⁅ℂ⁆ Module.End ℂ V)

private def cohomologyEquivCochainsOfDifferentialZero
    (hd : ∀ (q : ℕ) (f : G [⋀^Fin q]→ₗ[ℂ] V), f ∈ Q.cochains κ π q →
      chevalleyEilenbergD π q f = 0) (q : ℕ) :
    Q.cohomology κ π q ≃ₗ[ℂ] Q.cochains κ π q := by
  have hc : Q.cocycles κ π q = Q.cochains κ π q := by
    refine le_antisymm inf_le_left (le_inf le_rfl ?_)
    intro f hf
    apply LinearMap.mem_ker.mpr
    funext x
    rw [← chevalleyEilenbergD_apply, hd q f hf, zero_apply]
    rfl
  have hb : Q.coboundaries κ π q = ⊥ := by
    cases q with
    | zero => rfl
    | succ q =>
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨f, hf, he⟩ := hz
      rw [Submodule.mem_bot]
      apply Subtype.ext
      ext x
      rw [← congrFun he x, ← chevalleyEilenbergD_apply, hd q f hf]
      rfl
  exact ((Q.coboundaries κ π q).quotEquivOfEqBot hb).trans (LinearEquiv.ofEq _ _ hc)

end ZeroDifferential

section MatrixFactor

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "jᵤ" => (harrisUnitaryLieProjection n I).comp (harrisDistinguishedLie d)

private theorem unitaryLieInclusion_distinguished (X : sl (Fin n) ℂ) :
    harrisUnitaryLieInclusion n I (jᵤ X) = harrisDistinguishedLie d X := by
  have h := harrisLie_sub_unitaryProjection n I (harrisDistinguishedLie d X)
  simp only [harrisDistinguishedLie_factor, zero_div, zero_smul] at h
  exact (sub_eq_zero.mp h).symm

private theorem unitaryDistinguished_mem (X : sl (Fin n) ℂ)
    (hX : X ∈ specialUnitaryCompactLie n (n - 1)) :
    jᵤ X ∈ (harrisUnitaryStabilizerPair n I d).kAlgebra := by
  change harrisUnitaryLieInclusion n I (jᵤ X) ∈ harrisKAlgebra n I d
  rw [unitaryLieInclusion_distinguished, harrisDistinguishedLie_mem_kAlgebra]
  exact hX

private theorem unitary_sub_distinguished_mem (X : HarrisUnitaryLieAlgebra n I) :
    ∃ Y : sl (Fin n) ℂ, X - jᵤ Y ∈ (harrisUnitaryStabilizerPair n I d).kAlgebra := by
  refine ⟨slProjection ℂ (Fin n) (X.matrices d), ?_⟩
  change harrisUnitaryLieInclusion n I (X - jᵤ _) ∈ harrisKAlgebra n I d
  rw [map_sub, unitaryLieInclusion_distinguished]
  exact sub_harrisDistinguishedLie_slProjection_mem d (harrisUnitaryLieInclusion n I X)

end MatrixFactor

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "j" => harrisPacketDistinguishedLie D C
local notation "jᵤ" => (harrisUnitaryLieProjection n I).comp (harrisDistinguishedLie d)

private theorem unitaryPairInclusion_distinguished (X : sl (Fin n) ℂ) :
    (ι).lieHom (jᵤ X) = j X := by
  change (D.complexLieChartEquiv C).symm (harrisUnitaryLieInclusion n I (jᵤ X)) = _
  rw [unitaryLieInclusion_distinguished]
  rfl

private theorem unitaryDistinguished_tensor {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ U)
    (τ : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (lieTensorRepresentation (π.comp (ι).lieHom) (τ.comp (ι).lieHom)).comp jᵤ =
      lieTensorRepresentation (π.comp j) (τ.comp j) := by
  apply LieHom.ext
  intro X
  apply TensorProduct.ext'
  intro x y
  simp only [LieHom.comp_apply, lieTensorRepresentation_tmul]
  rw [← unitaryPairInclusion_distinguished D C X]
  rfl

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "ξ" => (ℂ ⊗[L] W)
local notation "κS" => restrictCompactAction P.compactAction S hK
local notation "πS" => restrictLieAction P.lie S hL
local notation "κξ" => D.coefficientKRepresentation C ρ
local notation "πξ" => D.coefficientLie ρ
local notation "κSᵤ" => (κS).comp (ι).groupHom
local notation "πSᵤ" => (πS).comp (ι).lieHom
local notation "κξᵤ" => (κξ).comp (ι).groupHom
local notation "πξᵤ" => (πξ).comp (ι).lieHom
local notation "κᵤ" => Representation.tprod κSᵤ κξᵤ
local notation "πᵤ" => lieTensorRepresentation πSᵤ πξᵤ

private theorem distinguishedDifferential_eq_zero
    (hP : P.IsUnitaryOnNormOne) (hπ : HasDualInfinitesimalCharacter D C ρ P)
    {q : ℕ} (g : sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] S ⊗[ℂ] ξ)
    (hg : g ∈ relativeCochains (lieTensorRepresentation ((πS).comp j) ((πξ).comp j))
      (specialUnitaryCompactLie n (n - 1)) q) :
    chevalleyEilenbergD (lieTensorRepresentation ((πS).comp j) ((πξ).comp j)) q g = 0 := by
  obtain ⟨c, hSΩ, hξΩ⟩ := harrisPacketSummandDistinguishedCasimir D C ρ P S hL hπ
  have hb := harrisPacketSummandInnerProductCore_skew P S hP hL
  have hh := harrisPacketCoefficientCompactForm_skew D C L ρ
  have hd := specialUnitaryDifferential_eq_zero_of_equal_casimirs
    (p := n - 1) (V := ↥S) (F := ξ) (π := (πS).comp j) (σ := (πξ).comp j) (f := g)
    (harrisPacketSummandInnerProductCore P S) (harrisPacketCoefficientCompactForm D C L ρ)
    hb hh c hSΩ hξΩ hg
  exact hd

/-- Every relative cochain for the restricted unitary pair has zero differential
when the summand is unitary and has the dual infinitesimal character. -/
theorem harrisPacketSummandUnitaryDifferential_eq_zero
    (hP : P.IsUnitaryOnNormOne) (hπ : HasDualInfinitesimalCharacter D C ρ P)
    (q : ℕ) (f : (HarrisUnitaryLieAlgebra n I) [⋀^Fin q]→ₗ[ℂ] S ⊗[ℂ] ξ)
    (hf : f ∈ (Q).cochains κᵤ πᵤ q) :
    chevalleyEilenbergD πᵤ q f = 0 := by
  let hd := distinguishedDifferential_eq_zero D C ρ P S hL hP hπ (q := q)
  let he := unitaryDistinguished_tensor D C πS πξ
  let hz := relativeDifferential_eq_zero_of_restrict πᵤ (k := (Q).kAlgebra) jᵤ
    (unitaryDistinguished_mem d) (unitary_sub_distinguished_mem d) (f := f) hf.1 he hd
  exact hz

/-- The cohomology of a Harris summand is the space of compact intertwiners from
the tangent exterior power tensored with the dual coefficient. -/
def harrisPacketSummandCohomologyEquivIntertwiners
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (hPχ : HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹)
    (hP : P.IsUnitaryOnNormOne) (hπ : HasDualInfinitesimalCharacter D C ρ P) (q : ℕ) :
    (D.archimedeanPair C).tensorCohomology κS πS κξ πξ q ≃ₗ[ℂ]
      (((Q).tangentExteriorAction q).tprod (Representation.dual κξᵤ)).IntertwiningMap κSᵤ := by
  let h₁ := harrisPacketSummandUnitaryCohomologyEquiv D C ρ P S hK hL χ hχ hPχ hπ q
  let h₂ := cohomologyEquivCochainsOfDifferentialZero (Q) (V := S ⊗[ℂ] ξ) κᵤ πᵤ
    (harrisPacketSummandUnitaryDifferential_eq_zero D C ρ P S hK hL hP hπ) q
  let h₃ := harrisPacketSummandUnitaryCochainsEquiv D C ρ P S hK hL q
  exact h₁.trans (h₂.trans h₃)

end Langlands.Shimura.KottwitzReal
