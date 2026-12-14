import Langlands.BaseChange.Unitary.SimilitudeIntegralVariables
import Langlands.BaseChange.Unitary.SimilitudeWeilPoints
import Langlands.Global.FiniteAlgebraAdelicCoordinates

/-! # Integral coordinates of the restricted group -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory Filter MvPolynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.GroupScheme
open Langlands.Global.FiniteAlgebraAdelicCoordinates
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k L B κ : Type} [Field k] [NumberField k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [Ring B] [Algebra k B] [Fintype κ]
  (b : Module.Basis κ k B) (σ : AlgebraInvolution k B)
  {d : ℕ} (a : Module.Basis (Fin d) k L)
local notation "V" => Langlands.Global.FinitePlace k
local notation "K[" v "]" => FiniteCompletion k v
local notation "T[" v "]" => (K[v] ⊗[k] L)
local notation "R" => (FiniteAdeles k ⊗[k] L)
local notation "G₀" => groupScheme b σ
local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G₀)
local notation "P[" S "]" => restrictedPointsEquiv (L := L) b σ S
local notation "Y[" v "]" => PlaceGroupPoints k H (Sum.inr v)

omit [FiniteDimensional k L] in
/-- Gluing scalar coordinates of local similitudes gives a global point over the
finite adelic tensor algebra because the relations hold after every evaluation. -/
theorem exists_similitudeTensorPoint (x : ∀ v : V, σ.Points T[v])
    (hx : ∀ i, EventuallyIntegral a (fun v => σ.similitudeValues b (x v) i)) :
    ∃ y : σ.Points R, ∀ v : V, σ.pointsMap (evalTensor v) y = x v := by
  let z (i : SimilitudeVariable κ) := ofCoordinates a
    (fun v => σ.similitudeValues b (x v) i) (hx i)
  have he (v : V) : (evalTensor v).comp (aeval z) =
      (σ.similitudeHom b (x v)).comp (σ.similitudeQuotient b) := by
    rw [similitudeHom_comp]
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact evalTensor_ofCoordinates a _ (hx i) v
  have hk : σ.similitudeIdeal b ≤ RingHom.ker (aeval z) := by
    intro p hp
    apply RingHom.mem_ker.mpr
    apply ext_evalTensor a
    intro v
    rw [← AlgHom.comp_apply, he, AlgHom.comp_apply, map_zero]
    have hp' : σ.similitudeQuotient b p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [hp', map_zero]
  let f := Ideal.Quotient.liftₐ (σ.similitudeIdeal b) (aeval z) hk
  refine ⟨σ.similitudePoint b f, fun v => ?_⟩
  have hf : (evalTensor v).comp f = σ.similitudeHom b (x v) := by
    apply Ideal.Quotient.algHom_ext
    exact he v
  exact ((similitudePoint_comp b σ f (evalTensor v)).symm.trans
    ((congrArg (σ.similitudePoint b) hf).trans (similitudePoint_similitudeHom b σ (x v))))

omit [FiniteDimensional k L] in
theorem eventuallyIntegral_similitudeTensorPoint (y : σ.Points R) (i : SimilitudeVariable κ) :
    EventuallyIntegral a (fun v => σ.similitudeValues b (σ.pointsMap (evalTensor v) y) i) := by
  have he (v : V) : σ.similitudeValues b (σ.pointsMap (evalTensor v) y) i =
      evalTensor v (σ.similitudeValues b y i) := by
    have hh := AlgHom.congr_fun (similitudeHom_map b σ (evalTensor v) y)
      (σ.similitudeQuotient b (X i))
    simp only [AlgHom.comp_apply, similitudeHom_quotient, aeval_X] at hh
    exact hh
  simp_rw [he]
  exact eventuallyIntegral_evalTensor a _

/-- Integral coordinates in the given extension basis for all variables
of the similitude group, including inverse variables. -/
def similitudeRestrictedIntegralVariables (v : V) : Set Y[v] :=
  {x | ∀ i j, (a.baseChange K[v]).repr (σ.similitudeValues b (P[K[v]] x) i) j ∈
    v.adicCompletionIntegers k}


private theorem finiteProjection_restrictedPoints [IsAffine (H).X.left]
    (v : V) (x : FiniteAdelicGroupPoints k H) :
    P[K[v]] (finiteTensorProjection k H v x) =
      σ.pointsMap (evalTensor v) (P[FiniteAdeles k] x) := by
  have hp : finiteTensorProjection k H v x =
      (H).affinePointMap (CommAlgCat.ofHom (FiniteAlgebraAdelicCoordinates.eval v)) x := by
    change atFinitePlace k H v (ofFinite k H x) = _
    rw [atFinitePlace_eq_finite, finite_ofFinite]
    rfl
  rw [hp]
  exact restrictedPointsEquiv_naturality b σ (FiniteAlgebraAdelicCoordinates.eval v) x


theorem isAdelicFamily_iff_similitudeRestrictedIntegralVariables [IsAffine (H).X.left]
    (x : ∀ i, PlaceGroupPoints k H i) :
    IsAdelicFamily k H x ↔ ∀ᶠ v in cofinite, x (.inr v) ∈
      similitudeRestrictedIntegralVariables b σ a v := by
  constructor
  · intro hx
    let y := finite k H (glue k H x hx)
    have h (v : V) : P[K[v]] (x (.inr v)) =
        σ.pointsMap (evalTensor v) (P[FiniteAdeles k] y) := by
      rw [← finiteProjection_restrictedPoints]
      unfold y
      rw [finiteTensorProjection_finite, atPlace_glue]
    apply eventually_all.mpr
    intro i
    filter_upwards [eventuallyIntegral_similitudeTensorPoint b σ a (P[FiniteAdeles k] y) i]
      with v hv
    rw [h]
    exact hv
  · intro hx
    obtain ⟨y, hy⟩ := exists_similitudeTensorPoint b σ a (fun v => P[K[v]] (x (.inr v)))
      fun i => hx.mono fun _ hv => hv i
    let z := (P[FiniteAdeles k]).symm y
    apply isAdelicFamily_of_eventually_eq k H x (ofFinite k H z)
    apply Eventually.of_forall
    intro v
    apply (P[K[v]]).injective
    change _ = P[K[v]] (finiteTensorProjection k H v z)
    rw [finiteProjection_restrictedPoints]
    unfold z
    rw [MulEquiv.apply_symm_apply, hy]

theorem eventually_similitudeRestrictedIntegralVariables [IsAffine (H).X.left]
    [LocallyOfFiniteType (H).X.hom] :
    ∀ᶠ v : V in cofinite, (similitudeDefaultLevel (G := H) v : Set Y[v]) =
      similitudeRestrictedIntegralVariables b σ a v :=
  eventually_eq_similitudeDefaultLevel _
    (isAdelicFamily_iff_similitudeRestrictedIntegralVariables b σ a)

end Langlands.BaseChange.Unitary
