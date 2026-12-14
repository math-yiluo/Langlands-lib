import Langlands.Representation.Shahidi.PinnedEvaluationLocalCoefficient
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # The unramified evaluation witnesses -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Conductor.UnramifiedPrincipalSeries GeneralLinear HarmonicAnalysis MeasureTheory
  NormalizedIntertwining RankinSelberg RankinSelberg.HighlyRamified Unramified Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T₀).generalLinearTopologicalGroup d

local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀
local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F

local notation "P" r:max => principalSeriesOfTuple F (fun _ : Fin (r + 1) => 1)

/-- The principal series of the constant-one tuple has trivial central character. -/
theorem trivialPrincipalSeries_centralCharacter (r : ℕ) :
    Classification.HasGLCentralCharacter F.Carrier (r + 1) (P r) 1 := by
  have h := principalSeriesOfTuple_hasGLCentralCharacter F (fun _ : Fin (r + 1) => 1)
  have he : (∏ i : Fin (r + 1), (characterTuple F (fun _ : Fin (r + 1) => 1) i).toMonoidHom) = 1 := by
    apply MonoidHom.ext
    intro a
    rw [MonoidHom.finsetProd_apply, MonoidHom.one_apply]
    change (∏ _ : Fin (r + 1), Unramified.character F 1 a) = 1
    simp
  rwa [he] at h

/-- The constant-one unramified principal series has an equivalent smooth
realization in each independently specified carrier universe. -/
theorem exists_trivialPrincipalSeries_equiv (ψ : UnitaryAdditiveCharacter F.Carrier) (r : ℕ) :
    ∃ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (r + 1) F.Carrier),
      Nonempty ((P r).Equiv A.representation) := by
  have hg := principalSeriesOfTuple_isGeneric F ψ (fun _ : Fin (r + 1) => 1) (by intro i; simp)
  let A := SmoothRep.of (P r) hg.2.1.1
  obtain ⟨B, _, e⟩ := padicIrreducibleSmoothSmallRealization.{uF, uF, uV} p F T₀ (r + 1) A hg.1
  exact ⟨B, e⟩

set_option maxHeartbeats 900000 in
/-- Transport a Whittaker-normalized spherical vector and its scalar Borel
evaluation test to an equivalent realization of the principal series. -/
theorem exists_pinnedSphericalTests (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hψ : (T₀).additiveConductor ψ = 0) {r : ℕ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}
    (E : (P r).Equiv π) (ℓ : glFunctionals ψ r π) (hℓ : ℓ.val ≠ 0) :
    ∃ (v : V) (e : V →ₗ[ℂ] ℂ),
      (∀ k ∈ maximalCompact T₀ (r + 1), π k v = v) ∧
      (∀ g, ℓ.val (π g v) =
        Spherical.sphericalWhittaker ϖ₀ (standardCharacter ψ r) q₀ (fun _ => 1) g) ∧
      (∀ w, (∀ k ∈ maximalCompact T₀ (r + 1), π k w = w) → w = e w • v) ∧
      (∀ g, e (π g v) = value ϖ₀ r
        (sphericalSection ϖ₀ r (show IsResidueCardinality (F := F.Carrier) q₀ from rfl) (fun _ => 1)) g) := by
  let L : glFunctionals ψ r (P r) := functionalsComap E.toIntertwiningMap ℓ
  have hL : L.val ≠ 0 := by
    intro h
    apply hℓ
    ext w
    obtain ⟨u, rfl⟩ := E.toLinearEquiv.surjective w
    exact LinearMap.congr_fun h u
  obtain ⟨v₀, hv₀, hW⟩ := exists_normalizedSphericalWhittakerVector F ψ hψ (r := r)
    (fun _ => 1) (by intro i; simp) L hL
  have hcond := hasIntegerConductor_of_additiveConductor_eq_zero F ψ hψ
  have hθ : Iwasawa.IsIntegrallyTrivial (ValuativeRel.valuation F.Carrier) (standardCharacter ψ r) := by
    intro u hu
    have hentry := ((Conductor.mem_integralSubgroup _ _ _).mp hu).1
    apply Units.ext
    rw [standardCharacter_apply, Units.val_one, UnitaryAdditiveCharacter.complex_apply,
      hcond.1 _ (Subring.sum_mem _ fun i _ => hentry _ _)]
    simp
  have hv : v₀ ≠ 0 := by
    intro hz
    have h := hW 1
    rw [hz, map_zero, map_zero, Spherical.sphericalWhittaker_one ϖ₀ q₀ _ hθ] at h
    exact zero_ne_one h
  obtain ⟨e₀, -, hline, hB⟩ := exists_sphericalPrincipalSeriesTest F (r := r) (fun _ => 1) v₀ hv₀ hv
  let e := e₀.comp E.symm.toLinearEquiv.toLinearMap
  have he (g : GeneralLinear (r + 1) F.Carrier) : π g (E v₀) = E ((P r) g v₀) :=
    (E.toIntertwiningMap.isIntertwining (P r) π g v₀).symm
  refine ⟨E v₀, e, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [he, hv₀ k hk]
  · intro g
    rw [he]
    exact hW g
  · intro w hw
    have hw' (k) (hk : k ∈ maximalCompact T₀ (r + 1)) : (P r) k (E.symm w) = E.symm w := by
      have h : (P r) k (E.symm w) = E.symm (π k w) :=
        (E.symm.toIntertwiningMap.isIntertwining π (P r) k w).symm
      rw [h, hw k hk]
    have h := congrArg E.toLinearEquiv (hline (E.symm w) hw')
    change E.toLinearEquiv (E.toLinearEquiv.symm w) = E.toLinearEquiv (e w • v₀) at h
    rw [E.toLinearEquiv.apply_symm_apply, map_smul] at h
    exact h
  · intro g
    rw [he]
    change e₀ (E.toLinearEquiv.symm (E.toLinearEquiv ((P r) g v₀))) = _
    rw [E.toLinearEquiv.symm_apply_apply]
    exact hB g

set_option maxHeartbeats 800000 in
private theorem fullDomain_of_equiv
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (hψ : (T₀).additiveConductor ψ = 0)
    {m n : ℕ} (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
    (A₀ : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B₀ : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (n + 1) F.Carrier))
    (h₁ : IsGeneric ψ m A₀.representation) (h₂ : IsGeneric ψ n B₀.representation)
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier (m + 1) A₀.representation 1)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier (n + 1) B₀.representation 1)
    (e₁ : A₀.representation.Equiv A.representation) (e₂ : B₀.representation.Equiv B.representation) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      (T₀).shahidiSourceDomain (Nat.succ_pos m) (Nat.succ_pos n) s A.representation B.representation
        (OpenCell.matrixHaar F (n + 1) (m + 1)) = ⊤ := by
  let : SigmaFinite ν.val.measure := by
    rw [selfDualHaar_eq_openCellHaar F ψ ν hψ]
    infer_instance
  obtain ⟨σ, hσ⟩ := shahidiSourceDomain_eq_top_of_irreducible.{uF, 0} F
    (Nat.succ_pos m) (Nat.succ_pos n) A₀ B₀ ψ ν hω₁ hω₂ ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩
  refine ⟨σ, fun s hs => shahidiSourceDomain_eq_top_of_equiv F A.representation B.representation
    e₁.symm e₂.symm ?_⟩
  rw [← selfDualRectangularMeasure_eq_matrixHaar F ψ ν hψ]
  exact hσ s hs

/-- The full source domain on a right half-plane for the normalized
unramified witnesses and any equivalent realizations. -/
theorem exists_trivialPrincipalSeries_fullDomain
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (hψ : (T₀).additiveConductor ψ = 0)
    {m n : ℕ} (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
    (e₁ : (P m).Equiv A.representation) (e₂ : (P n).Equiv B.representation) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      (T₀).shahidiSourceDomain (Nat.succ_pos m) (Nat.succ_pos n) s A.representation B.representation
        (OpenCell.matrixHaar F (n + 1) (m + 1)) = ⊤ := by
  have h₁ := principalSeriesOfTuple_isGeneric F ψ (fun _ : Fin (m + 1) => 1) (by intro i; simp)
  have h₂ := principalSeriesOfTuple_isGeneric F ψ (fun _ : Fin (n + 1) => 1) (by intro i; simp)
  exact fullDomain_of_equiv F ψ ν hψ A B (SmoothRep.of (P m) h₁.2.1.1) (SmoothRep.of (P n) h₂.2.1.1)
    h₁ h₂ (trivialPrincipalSeries_centralCharacter F m) (trivialPrincipalSeries_centralCharacter F n) e₁ e₂

end Langlands.Shahidi
