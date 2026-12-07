import Langlands.Covering.KazhdanPatterson.KPWhittakerStableIntegral
import Langlands.Covering.KazhdanPatterson.KPRankOneWeylLifts
import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence

/-! # The simple-reflection Gauss formula in open-cell coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The simple positive root section, as a map into the Whittaker subgroup. -/
def kpWhittakerSimpleRoot (i : Fin r) (a : F) : kpWhittakerSubgroup σ D hn :=
  ⟨kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a,
    kpTransvectionPowerLift_mem_kpWhittakerSubgroup σ hn D Fin.castSucc_lt_succ a⟩

@[simp] theorem kpWhittakerSimpleRoot_coe (i : Fin r) (a : F) :
    (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a := rfl

theorem kpWhittakerSimpleRoot_add (i : Fin r) (a b : F) :
    kpWhittakerSimpleRoot σ D hn i (a + b) =
      kpWhittakerSimpleRoot σ D hn i a * kpWhittakerSimpleRoot σ D hn i b :=
  Subtype.ext (kpTransvectionPowerLift_simple_mul σ hn i a b).symm

theorem continuous_kpWhittakerSimpleRoot (i : Fin r) :
    letI := D.topology
    Continuous (kpWhittakerSimpleRoot σ D hn i) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (continuous_kpTransvectionPowerLift_simple σ hn D i).subtype_mk _

theorem kpWhittakerCharacter_simpleRoot (ψ : UnitaryAdditiveCharacter F) (i : Fin r) (a : F) :
    (kpWhittakerCharacter σ D hn ψ (kpWhittakerSimpleRoot σ D hn i a) : ℂ) = ψ.complex a := by
  change ψ.complex
    (∑ j : Fin r, (projection σ (kpWhittakerSimpleRoot σ D hn i a)).val j.castSucc j.succ) =
      ψ.complex a
  rw [kpWhittakerSimpleRoot_coe, projection_kpTransvectionPowerLift σ hn]
  congr 1
  rw [Finset.sum_eq_single i]
  · change Matrix.transvection i.castSucc i.succ a i.castSucc i.succ = a
    simp [Matrix.transvection, Matrix.add_apply, (Fin.castSucc_lt_succ (i := i)).ne]
  · intro j _ hji
    have hne : i.castSucc ≠ j.castSucc := fun h =>
      hji (Fin.castSucc_injective r h).symm
    change Matrix.transvection i.castSucc i.succ a j.castSucc j.succ = 0
    simp [Matrix.transvection, Matrix.add_apply, hne,
      (Fin.castSucc_lt_succ (i := j)).ne]
  · simp

/-- The standard Whittaker character with its open-kernel proof. -/
def kpWhittakerSmoothCharacter (ψ : UnitaryAdditiveCharacter F) :
    letI := D.topology
    Induction.SmoothCharacter ℂ (kpWhittakerSubgroup σ D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact ⟨kpWhittakerCharacter σ D hn ψ, isOpen_ker_kpWhittakerCharacter σ D hn ψ⟩

/-- The diagonal factor of the simple Gauss decomposition, as an inducing-group element. -/
def kpSimpleWhittakerGaussFactor (i : Fin r) (g : σ.Extension)
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (t : Fˣ) : kpBorel σ :=
  ⟨kpSimpleResidueChangeLift σ g i t, leviPreimage_le_kpBorel
    (torusOfProjection σ _ _ (projection_kpSimpleResidueChangeLift σ hn g i t hg)).property⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSimpleWhittakerGaussFactor_coe (i : Fin r) (g : σ.Extension)
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (t : Fˣ) :
    (kpSimpleWhittakerGaussFactor σ hn i g hg t : σ.Extension) =
      kpSimpleResidueChangeLift σ g i t := rfl

private theorem revPerm_succ_castSucc (i : Fin r) :
    Fin.revPerm i.succ = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

private theorem revPerm_castSucc_succ (i : Fin r) :
    Fin.revPerm i.castSucc = i.rev.succ := by
  apply Fin.ext
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

/-- In the open-cell coordinate at `w⁻¹`, the lower root factor becomes a
left translation by the reversed simple root with parameter `t⁻¹`. -/
theorem kpSimpleGauss_openCell (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm)
    (t : Fˣ) (q : kpWhittakerSubgroup σ D hn) :
    g⁻¹ * (kpWhittakerSimpleRoot σ D hn i (t : F) : σ.Extension) * (w⁻¹ * (q : σ.Extension)) =
      (kpWhittakerSimpleRoot σ D hn i ((t : F)⁻¹) : σ.Extension) *
        ((kpSimpleWhittakerGaussFactor σ hn i g hg t : σ.Extension) *
          (w⁻¹ * ((kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹) * q :
            kpWhittakerSubgroup σ D hn) : σ.Extension))) := by
  let a := (t : F)⁻¹
  let h := simpleSwap_castSucc_ne_succ i
  have hrev : w * kpTransvectionPowerLift σ h.symm a * w⁻¹ =
      (kpWhittakerSimpleRoot σ D hn i.rev a : σ.Extension) :=
    (conj_kpTransvectionPowerLift_of_permutation σ hw h.symm a).trans
      (kpTransvectionPowerLift_congr σ _ _ (revPerm_succ_castSucc i) (revPerm_castSucc_succ i) a)
  have hmove : kpTransvectionPowerLift σ h.symm a * (w⁻¹ * (q : σ.Extension)) =
      w⁻¹ * ((kpWhittakerSimpleRoot σ D hn i.rev a : σ.Extension) * (q : σ.Extension)) := by
    rw [← hrev]
    group
  rw [kpWhittakerSimpleRoot_coe, inv_mul_kpTransvectionPowerLift_eq σ hn hg,
    kpWhittakerSimpleRoot_coe, kpSimpleWhittakerGaussFactor_coe, Subgroup.coe_mul]
  simp only [mul_assoc]
  exact congrArg (fun x => kpTransvectionPowerLift σ h a *
    (kpSimpleResidueChangeLift σ g i t * x)) hmove

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 600000 in
/-- Evaluation of the simple intertwining integrand on the open cell.
The upper factor acts trivially, and the diagonal factor acts by the
normalized inducing representation. -/
theorem kpBorelInduced_eval_simpleGauss_openCell
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))
    (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm) (t : Fˣ) :
    letI := D.topology
    let ρ := kpBorelInducing σ D hn ε τ
    ∀ (f : Induction.SmoothFunctions (kpBorel σ) ρ) (q : kpWhittakerSubgroup σ D hn),
      Induction.eval (kpBorel σ) ρ f
        (g⁻¹ * (kpWhittakerSimpleRoot σ D hn i (t : F) : σ.Extension) * (w⁻¹ * (q : σ.Extension))) =
        ρ (kpSimpleWhittakerGaussFactor σ hn i g hg t)
          (Induction.eval (kpBorel σ) ρ f
            (w⁻¹ * ((kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹) * q :
              kpWhittakerSubgroup σ D hn) : σ.Extension))) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ f q
  let u := kpWhittakerSimpleRoot σ D hn i ((t : F)⁻¹)
  let p : kpBorel σ := ⟨u, kpWhittakerSubgroup_le_kpBorel σ D hn u.property⟩
  let a := kpSimpleWhittakerGaussFactor σ hn i g hg t
  let y := w⁻¹ * ((kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹) * q :
    kpWhittakerSubgroup σ D hn) : σ.Extension)
  let ev := Induction.eval (kpBorel σ) ρ f
  calc
    _ = ev ((p : σ.Extension) * ((a : σ.Extension) * y)) :=
      congrArg ev (kpSimpleGauss_openCell σ D hn i hg hw t q)
    _ = ρ p (ev ((a : σ.Extension) * y)) := Induction.eval_covariant (kpBorel σ) ρ f p _
    _ = ev ((a : σ.Extension) * y) :=
      kpBorelInducing_apply_of_mem σ D hn ε τ p u.property _
    _ = _ := Induction.eval_covariant (kpBorel σ) ρ f a y

set_option maxHeartbeats 600000 in
/-- In the character-weighted integrand, the open-cell translation contributes
the simple-root factor `ψ(t⁻¹)`. -/
theorem kpJacquetIntegrand_simpleGauss_openCell
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))
    (ψ : UnitaryAdditiveCharacter F) (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm) (t : Fˣ) :
    letI := D.topology
    let ρ := kpBorelInducing σ D hn ε τ
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    ∀ (ℓ : τ.obj.obj →ₗ[ℂ] ℂ) (f : Induction.SmoothFunctions (kpBorel σ) ρ)
        (q : kpWhittakerSubgroup σ D hn),
      (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (Induction.eval (kpBorel σ) ρ f
        (g⁻¹ * (kpWhittakerSimpleRoot σ D hn i (t : F) : σ.Extension) * (w⁻¹ * (q : σ.Extension)))) =
        ψ.complex ((t : F)⁻¹) *
          jacquetCellIntegrand ρ θ w (ℓ.comp (ρ (kpSimpleWhittakerGaussFactor σ hn i g hg t)))
            f (kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹) * q) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ θ ℓ f q
  let v := kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹)
  let a := kpSimpleWhittakerGaussFactor σ hn i g hg t
  let y := w⁻¹ * ((v * q : kpWhittakerSubgroup σ D hn) : σ.Extension)
  have hψ : (θ.toMonoidHom v : ℂ) = ψ.complex ((t : F)⁻¹) :=
    kpWhittakerCharacter_simpleRoot σ D hn ψ i.rev _
  have hu : θ.toMonoidHom v * θ.toMonoidHom (v * q)⁻¹ = θ.toMonoidHom q⁻¹ := by
    simp only [map_inv, map_mul, mul_inv_rev]
    rw [← mul_assoc, mul_comm (θ.toMonoidHom v), mul_assoc, mul_inv_cancel, mul_one]
  have hc : ψ.complex ((t : F)⁻¹) * (θ.toMonoidHom (v * q)⁻¹ : ℂ) =
      (θ.toMonoidHom q⁻¹ : ℂ) := by
    rw [← hψ, ← Units.val_mul, hu]
  calc
    _ = (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (ρ a (Induction.eval (kpBorel σ) ρ f y)) :=
      congrArg (fun z => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ z)
        (kpBorelInduced_eval_simpleGauss_openCell σ D hn ε τ i hg hw t f q)
    _ = _ := by
      change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (ρ a (Induction.eval (kpBorel σ) ρ f y)) =
        ψ.complex ((t : F)⁻¹) * ((θ.toMonoidHom (v * q)⁻¹ : ℂ) *
          ℓ (ρ a (Induction.eval (kpBorel σ) ρ f y)))
      rw [← mul_assoc, hc]

end Langlands.KazhdanPatterson
