import Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal
import Langlands.GroupScheme.FiniteAlgebraSemilinearInvolutionChart
import Langlands.Automorphic.HarrisConjPlaceInverseTranspose

/-! # Local components of Clozel's involution in matrix charts

Let `E/E₀` be a CM extension with complex conjugation `c`, `A` a central simple `E`-algebra with
an involution of the second kind, and `G` the unit group of `A`. For a finite place `p` of `E`
with conjugate place `q = c(p)`, the local component `θ_p : G(E_q) ≃* G(E_p)` of Clozel's
involution reads `X ↦ g ι(α(X)) g⁻¹` in any matrix charts at `q` and `p`, where `α` applies the
completion isomorphism `E_q ≃ E_p` entrywise and `ι` is the inverse transpose.

Consequently, if representations `τ_p` and `τ_q` of `G(E_p)` and `G(E_q)` agree in matrix charts
with representations `π_p` and `π_q` of `GL_{r+1}(E_p)` and `GL_{r+1}(E_q)`, and
`π_p ∘ α ≅ π_q ∘ ι`, then `τ_p ∘ θ_p ≅ τ_q`. For the local components `π_p`, `π_q` of a spectral
presentation of a conjugate self-dual cuspidal realization over `E` with compact adele quotient,
with `π_p` and `π_q` irreducible and `π_q` admissible, the hypothesis `π_p ∘ α ≅ π_q ∘ ι` is
`Langlands.Global.Harris.nonempty_equiv_localComponent_conjPlace`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CMConjugation
open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary Langlands.Automorphic
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Equivalences

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- An equivalence of representations intertwines the two actions. -/
theorem representationEquiv_apply_apply {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (φ : Representation.Equiv ρ σ) (g : G) (v : V) : φ (ρ g v) = σ g (φ v) :=
  Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v

/-- The operator `ρ(g)` as a linear automorphism of the carrier. -/
def representationLinearEquiv (ρ : Representation ℂ G V) (g : G) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← _root_.map_mul, mul_inv_cancel,
        _root_.map_one]
      rfl)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← _root_.map_mul, inv_mul_cancel,
        _root_.map_one]
      rfl)

@[simp] theorem representationLinearEquiv_apply (ρ : Representation ℂ G V) (g : G) (v : V) :
    representationLinearEquiv ρ g v = ρ g v := rfl

end Equivalences

/-- Inverse transpose commutes with entrywise application of a ring homomorphism. -/
theorem inverseTranspose_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    GeneralLinear.inverseTranspose n S (Matrix.GeneralLinearGroup.map f g) =
      Matrix.GeneralLinearGroup.map f (GeneralLinear.inverseTranspose n R g) := by
  apply Units.ext
  ext i j
  rfl

section Division

set_option backward.isDefEq.respectTransparency false

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)

/-- The matrix chart of the division group at a finite place determined by an identification
`s` of the completed algebra with a matrix algebra. -/
abbrev divisionMatrixChart {m : ℕ} (v : Langlands.Global.FinitePlace E)
    (s : CompletedAlgebra E A v ≃ₐ[FiniteCompletion E v]
      Matrix (Fin m) (Fin m) (FiniteCompletion E v)) :
    PlaceGroupPoints E Gd (.inr v) ≃* Matrix.GeneralLinearGroup (Fin m) (FiniteCompletion E v) :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (placeCompletion E (.inr v))).trans
    (Units.mapEquiv s.toRingEquiv.toMulEquiv)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
/-- **Chart formula for `θ_p`.** In matrix charts at `q = c(p)` and at `p`, the local
component of Clozel's involution is `X ↦ g ι(α(X)) g⁻¹`, where `α` applies the completion
isomorphism `E_q ≃ E_p` entrywise and `ι` is the inverse transpose. -/
theorem exists_divisionMatrixChart_divisionLocalInvolution {m : ℕ}
    (p : Langlands.Global.FinitePlace E)
    (sq : CompletedAlgebra E A (conjFinitePlace E₀ p) ≃ₐ[FiniteCompletion E (conjFinitePlace E₀ p)]
      Matrix (Fin m) (Fin m) (FiniteCompletion E (conjFinitePlace E₀ p)))
    (sp : CompletedAlgebra E A p ≃ₐ[FiniteCompletion E p]
      Matrix (Fin m) (Fin m) (FiniteCompletion E p)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin m) (FiniteCompletion E p),
      ∀ u : PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p)),
        divisionMatrixChart p sp (divisionLocalInvolution D p u) =
          g * GeneralLinear.inverseTranspose m (FiniteCompletion E p)
            (Matrix.GeneralLinearGroup.map
              (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom
              (divisionMatrixChart (conjFinitePlace E₀ p) sq u)) * g⁻¹ := by
  obtain ⟨g, hg⟩ := (semilinearInvolution D).exists_matrixChart_unitsEquiv
    (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p)
    (isConjCompatible_finiteCompletionEquiv D p) sq sp
  refine ⟨g, fun u => ?_⟩
  refine Eq.trans ?_ (hg (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (placeCompletion E (.inr (conjFinitePlace E₀ p))) u))
  change Units.mapEquiv sp.toRingEquiv.toMulEquiv
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) _
        ((semilinearInvolution D).pointsEquiv (Module.finBasis E A)
          (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p)
          (isConjCompatible_finiteCompletionEquiv D p) u)) = _
  rw [FiniteAlgebraUnits.SemilinearInvolution.affinePointsEquiv_pointsEquiv]
  rfl

omit [NumberField E₀] [IsScalarTower E₀ E A] in
/-- **Transfer of the local comparison through the chart formula.** Let `τ_p` and `τ_q` be
representations of `G(E_p)` and `G(E_q)`, `q = c(p)`, that agree in matrix charts with
representations `π_p` and `π_q` of `GL_{r+1}(E_p)` and `GL_{r+1}(E_q)`. If
`π_p ∘ α ≅ π_q ∘ ι`, then `τ_p ∘ θ_p ≅ τ_q`. -/
theorem nonempty_equiv_comp_divisionLocalInvolution {r : ℕ}
    (p : Langlands.Global.FinitePlace E) {Xp Xq Yp Yq : ModuleCat ℂ}
    (πp : Representation ℂ (FiniteLocalGL E (r + 1) p) Xp)
    (πq : Representation ℂ (FiniteLocalGL E (r + 1) (conjFinitePlace E₀ p)) Xq)
    (τp : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) Yp)
    (τq : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) Yq)
    (hp : IsSplitLocalTransfer (A := A) p Xp πp Yp τp)
    (hq : IsSplitLocalTransfer (A := A) (conjFinitePlace E₀ p) Xq πq Yq τq)
    (hπ : Nonempty (Representation.Equiv
      (πp.comp (Matrix.GeneralLinearGroup.map
        (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom))
      (πq.comp (GeneralLinear.inverseTranspose (r + 1)
        (FiniteCompletion E (conjFinitePlace E₀ p))).toMonoidHom))) :
    Nonempty (Representation.Equiv (τp.comp (divisionLocalInvolution D p).toMonoidHom) τq) := by
  obtain ⟨sp, ⟨φp⟩⟩ := hp
  obtain ⟨sq, ⟨φq⟩⟩ := hq
  obtain ⟨Φ⟩ := hπ
  have φp' : Representation.Equiv (πp.comp (divisionMatrixChart p sp).toMonoidHom) τp := φp
  have φq' : Representation.Equiv
      (πq.comp (divisionMatrixChart (conjFinitePlace E₀ p) sq).toMonoidHom) τq := φq
  obtain ⟨g, hg⟩ := exists_divisionMatrixChart_divisionLocalInvolution D p sq sp
  refine ⟨Representation.Equiv.mk
    (φp'.symm.toLinearEquiv ≪≫ₗ representationLinearEquiv πp g⁻¹ ≪≫ₗ Φ.toLinearEquiv ≪≫ₗ
      φq'.toLinearEquiv) fun u => LinearMap.ext fun x => ?_⟩
  change φq' (Φ (πp g⁻¹ (φp'.symm (τp (divisionLocalInvolution D p u) x)))) =
    τq u (φq' (Φ (πp g⁻¹ (φp'.symm x))))
  rw [representationEquiv_apply_apply φp'.symm]
  change φq' (Φ (πp g⁻¹ (πp (divisionMatrixChart p sp (divisionLocalInvolution D p u))
    (φp'.symm x)))) = _
  rw [hg u]
  have h1 : πp g⁻¹ (πp (g * GeneralLinear.inverseTranspose (r + 1) (FiniteCompletion E p)
      (Matrix.GeneralLinearGroup.map
        (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom
        (divisionMatrixChart (conjFinitePlace E₀ p) sq u)) * g⁻¹) (φp'.symm x)) =
      πp (Matrix.GeneralLinearGroup.map
        (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom
        (GeneralLinear.inverseTranspose (r + 1) _
          (divisionMatrixChart (conjFinitePlace E₀ p) sq u))) (πp g⁻¹ (φp'.symm x)) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← _root_.map_mul, ← _root_.map_mul,
      inverseTranspose_map]
    congr 2
    group
  rw [h1]
  have h2 := representationEquiv_apply_apply Φ
    (GeneralLinear.inverseTranspose (r + 1) _ (divisionMatrixChart (conjFinitePlace E₀ p) sq u))
    (πp g⁻¹ (φp'.symm x))
  change Φ (πp (Matrix.GeneralLinearGroup.map
      (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom
      (GeneralLinear.inverseTranspose (r + 1) _
        (divisionMatrixChart (conjFinitePlace E₀ p) sq u))) _) =
    πq (GeneralLinear.inverseTranspose (r + 1) _ (GeneralLinear.inverseTranspose (r + 1) _
      (divisionMatrixChart (conjFinitePlace E₀ p) sq u))) _ at h2
  rw [h2, GeneralLinear.inverseTranspose_involutive]
  exact representationEquiv_apply_apply φq' u _

end Division

end Langlands.Shimura.HarrisClozel
