import Langlands.Endoscopy.GenericIntertwining.SplitCellTest
import Langlands.Endoscopy.GenericIntertwining.UnitaryCellTest
import Langlands.Endoscopy.SL2ContinuationProof
import Langlands.Endoscopy.SU21.JacquetProof

/-! # Both normalized Borel actions from one inducing torus -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General GroupScheme.SplitExistence HarmonicAnalysis

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D P : Parabolic H} {w : Lift D P} {π : Representation ℂ D.M V}
    {ω : Module.Dual ℂ V} {F : Type*} [Field F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {s : ℂ}

/-- Geometric data of the diagonal, independent of the inducing action. -/
structure RootTorus (D : Parabolic H) (m : Fˣ → H) : Prop where
  levi : ∀ a, m a ∈ D.M
  unimodular : IsUnimodularModulus D.N D.closed
  half : ∀ a, (D.half.toMonoidHom ⟨m a, D.split.levi_le (levi a)⟩ : ℂ) =
    TateRecovery.absPower a 1

namespace RootTorus

variable {m : Fˣ → H} (d : RootTorus D m) (p : RootTorus P m)

/-- Eigenvalue of the functional on the inducing representation, before
inflation to the parabolic and multiplication by its positive half modulus. -/
def Eigen (π : Representation ℂ D.M V) (ω : Module.Dual ℂ V) (χ : Fˣ → ℂ) (s : ℂ) : Prop :=
  ∀ a v, ω (π ⟨m a, d.levi a⟩ v) = χ a * TateRecovery.absPower a s * ω v

variable {d} {χ : Fˣ → ℂ}

theorem normalized (h : d.Eigen π ω χ s) (a : Fˣ) (n : D.N) (v : V) :
    ω (twist D.half.toMonoidHom (π.comp D.split.projection)
      ⟨m a * n, D.P.mul_mem (D.split.levi_le (d.levi a)) (D.split.unipotent_le n.2)⟩ v) =
      χ a * TateRecovery.absPower a (s + 1) * ω v := by
  let t : D.M := ⟨m a, d.levi a⟩
  let u : D.P := ⟨t, D.split.levi_le t.2⟩
  let y : D.P := ⟨n, D.split.unipotent_le n.2⟩
  have hu : D.split.projection u = t := D.split.projection_levi t
  have hy : D.split.projection y = 1 := D.split.projection_unipotent n
  have hn : D.half.toMonoidHom y = 1 :=
    closedHalfCharacter_unipotent D.split D.closed d.unimodular n
  change ω ((D.half.toMonoidHom (u * y) : ℂ) • π (D.split.projection (u * y)) v) = _
  rw [map_smul, smul_eq_mul, map_mul, map_mul, hu, hy, hn, mul_one, mul_one,
    show (D.half.toMonoidHom u : ℂ) = _ from d.half a, show ω (π t v) = _ from h a v,
    ← SL2.absPower_mul_absPower]
  ring

/-- Pull back the inducing action by the representative. The torus
permutation accounts for the full change of exponent. -/
theorem transport (h : d.Eigen π ω χ s) (σ : Fˣ → Fˣ)
    (hm : ∀ a, w.rep⁻¹ * m a = m (σ a) * w.rep⁻¹)
    (hs : ∀ a, TateRecovery.absPower (σ a) s = TateRecovery.absPower a (-s)) :
    p.Eigen (w.act π) ω (χ ∘ σ) (-s) := by
  intro a v
  have he : w.levi.symm ⟨m a, p.levi a⟩ = ⟨m (σ a), d.levi (σ a)⟩ := by
    apply Subtype.ext
    change w.rep⁻¹ * m a * w.rep = _
    rw [hm, mul_assoc, inv_mul_cancel, mul_one]
  change ω (π (w.levi.symm ⟨m a, p.levi a⟩) v) = _
  rw [he, h, hs]
  rfl

section Split
open SL2
variable {ι : G F →* H} {η : Quasicharacter F}

theorem split (d : RootTorus D (fun a => ι (sl2Diag a))) (hn : ∀ x, ι (sl2Upper x) ∈ D.N)
    (h : d.Eigen π ω (fun a => (η a : ℂ)) s) : SplitWeight D π ω ι η s := by
  have hm (a : Fˣ) (b : F) : ι (sl2Diag a * sl2Upper b) ∈ D.P := by
    rw [map_mul]
    exact D.P.mul_mem (D.split.levi_le (d.levi a)) (D.split.unipotent_le (hn b))
  refine ⟨hm, fun a b v => Eq.trans ?_ (normalized h a ⟨_, hn b⟩ v)⟩
  exact congrArg (fun x => ω (twist D.half.toMonoidHom (π.comp D.split.projection) x v))
    (Subtype.ext (map_mul ι _ _))

/-- The split lift is the inverse of the Weyl element used on the
Jacquet cell. Its action on the diagonal is inversion. -/
theorem split_pair [MeasurableSpace F] [MeasurableSpace w.domain]
    {ξ : Measure w.domain} {ν : Measure F}
    (r : RankOneChart D.N P.N w.rep ξ (shahidiWeyl F) sl2Upper ν)
    (d : RootTorus D (fun a => r.ι (sl2Diag a)))
    (p : RootTorus P (fun a => r.ι (sl2Diag a)))
    (hn : ∀ x, r.ι (sl2Upper x) ∈ D.N) (h : d.Eigen π ω (fun a => (η a : ℂ)) s) :
    SplitWeight D π ω r.ι η s ∧ SplitWeight P (w.act π) ω r.ι η⁻¹ (-s) := by
  refine ⟨split d hn h, split p r.root ?_⟩
  have he (a : Fˣ) : w.rep⁻¹ * r.ι (sl2Diag a) = r.ι (sl2Diag a⁻¹) * w.rep⁻¹ := by
    have hw : r.ι sl2Weyl = w.rep⁻¹ := by
      have h0 : r.ι (sl2Weyl⁻¹) = w.rep := r.lift
      rw [map_inv] at h0
      exact inv_eq_iff_eq_inv.mp h0
    rw [← hw, ← map_mul, weyl_action, map_mul]
  have ht := transport p h Inv.inv he (fun a => absPower_inv' a s)
  intro a v
  rw [ht, Function.comp_apply, map_inv]
  rfl

end Split

section Unitary
open SU21 GroupScheme.SU3Root
variable {E : Type*} [Field E] [CharZero E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    {ι : group F E →* H} {η : Quasicharacter E}
    {δ : ContinuousMonoidHom (normOne F E) ℂˣ}

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem unitary (d : RootTorus D (fun a => ι (SU21.m F E a)))
    (hn : ∀ b c, ι (n b c) ∈ D.N)
    (h : d.Eigen π ω (fun a => (η a : ℂ) * (δ ((ratio F a)⁻¹) : ℂ)) s) :
    UnitaryWeight D π ω ι η δ s := by
  have hm (a : Eˣ) (b : E) (c : TraceZero F E) : ι (SU21.m F E a * n b c) ∈ D.P := by
    rw [map_mul]
    exact D.P.mul_mem (D.split.levi_le (d.levi a)) (D.split.unipotent_le (hn b c))
  refine ⟨hm, fun a b c v => Eq.trans ?_ (normalized h a ⟨_, hn b c⟩ v)⟩
  exact congrArg (fun x => ω (twist D.half.toMonoidHom (π.comp D.split.projection) x v))
    (Subtype.ext (map_mul ι _ _))

variable [FiniteDimensional F E] [IsModuleTopology F E]
local notation "σ" => barUnit (fieldInvolution F E)

/-- The inverse Galois conjugate of the diagonal preserves its ratio
and reverses the unramified exponent. -/
theorem unitary_pair [MeasurableSpace (E × TraceZero F E)] [MeasurableSpace w.domain]
    {ξ : Measure w.domain} {ν : Measure (E × TraceZero F E)}
    (r : RankOneChart D.N P.N w.rep ξ (SU21.w F E)
      (fun b : E × TraceZero F E => n b.1 b.2) ν)
    (d : RootTorus D (fun a => r.ι (SU21.m F E a)))
    (p : RootTorus P (fun a => r.ι (SU21.m F E a)))
    (hn : ∀ b c, r.ι (n b c) ∈ D.N)
    (h : d.Eigen π ω (fun a => (η a : ℂ) * (δ ((ratio F a)⁻¹) : ℂ)) s) :
    UnitaryWeight D π ω r.ι η δ s ∧
      UnitaryWeight P (w.act π) ω r.ι (reflected F η) δ (-s) := by
  refine ⟨unitary d hn h, unitary p (fun b c => r.root (b,c)) ?_⟩
  have he (a : Eˣ) : w.rep⁻¹ * r.ι (SU21.m F E a) =
      r.ι (SU21.m F E (σ a)⁻¹) * w.rep⁻¹ := by
    have hw : r.ι (SU21.w F E)⁻¹ = w.rep⁻¹ := (map_inv _ _).trans (congrArg Inv.inv r.lift)
    rw [← hw, ← map_mul, w_mul_m, map_mul]
  have hp (a : Eˣ) : TateRecovery.absPower (σ a)⁻¹ s = TateRecovery.absPower a (-s) := by
    rw [SL2.absPower_inv']
    unfold TateRecovery.absPower
    rw [barUnit_val, fieldInvolution_bar, abs_conjugation]
  have ht := transport p h (fun a => (σ a)⁻¹) he hp
  intro a v
  have hr : ratio F (σ a)⁻¹ = ratio F a := by
    apply Subtype.ext
    change (σ a)⁻¹ / σ (σ a)⁻¹ = a / σ a
    rw [map_inv, barUnit_barUnit, inv_div_inv]
  rw [ht, Function.comp_apply, hr, map_inv η]
  rfl

end Unitary

end RootTorus
end Langlands.Endoscopy.GenericIntertwining
