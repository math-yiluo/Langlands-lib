import Langlands.BaseChange.Unitary.UnramifiedFourierSections
import Langlands.Representation.Intertwining.EquivariantInterpolationProof

/-! # Normalized Weyl operators in the fixed compact picture -/
noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

open CompactSections

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable {M : RationalBorelModel k B} {H : OpenSubgroup G}
variable {χ₀ : B.UnitaryParameters} (e : ∀ χ : B.UnitaryParameters, Fixed H χ₀ ≃ₗ[ℂ] Fixed H χ)
  (he : ∀ χ κ f, row H χ κ (e χ f) = row H χ₀ κ f)

variable {T : TorusCoordinates B} {R : RootData T} {RM : RationalRootModel M R}
  (hI : UnramifiedBorelIwasawaDecomposition M) (hC : UnramifiedHyperspecialChamber R M RM)

include hI hC in
theorem unique_limit {w : B.W} {χ ψ : B.UnramifiedCharacter} {A A' : WeylIntertwiner χ ψ}
    (ha : HasUniformIntertwiningLimit R w χ ψ A)
    (ha' : HasUniformIntertwiningLimit R w χ ψ A') : A = A' := by
  obtain ⟨n, hn⟩ := hC.2.1 w
  obtain ⟨ν, hν⟩ := hC.2.2
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level hI
  intro κ
  choose fs hfs using fun s => extend M (isIwasawa hI hC) f (T.radialTwist χ ν s)
  exact tendsto_nhds_unique ((ha n ν hn hν f fs hfs).2 κ) ((ha' n ν hn hν f fs hfs).2 κ)

/-- Write a Weyl arrow in the flat trivialization of the fixed spaces. -/
def transport {χ ψ : B.UnitaryParameters} (A : WeylIntertwiner χ.val ψ.val) :
    Module.End ℂ (Fixed H χ₀) :=
  (e ψ).symm.toLinearMap.comp ((A.toLinearMap.comp (sectionMap e χ)).codRestrict
    (Fixed H ψ) (fun f => map_fixed A (e χ f).property))

theorem section_transport {χ ψ : B.UnitaryParameters} (A : WeylIntertwiner χ.val ψ.val)
    (f : Fixed H χ₀) : sectionMap e ψ (transport e (χ := χ) (ψ := ψ) A f) =
      A (sectionMap e χ f) := by
  simp only [sectionMap, transport, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem section_inj (χ : B.UnitaryParameters) : Function.Injective (sectionMap e χ) :=
  fun _ _ h => (e χ).injective (Subtype.ext h)

theorem transport_id (χ : B.UnitaryParameters) :
    transport e (χ := χ) (ψ := χ) (Representation.IntertwiningMap.id _) = 1 := by
  apply LinearMap.ext
  intro f
  apply section_inj e χ
  rw [section_transport]
  rfl

theorem transport_comp {χ ψ ξ : B.UnitaryParameters} (A : WeylIntertwiner ψ.val ξ.val)
    (C : WeylIntertwiner χ.val ψ.val) :
    transport e (χ := χ) (ψ := ξ) (A.comp C) =
      transport e (χ := ψ) (ψ := ξ) A * transport e (χ := χ) (ψ := ψ) C := by
  apply LinearMap.ext
  intro f
  apply section_inj e ξ
  rw [Module.End.mul_apply, section_transport, section_transport, section_transport]
  rfl

variable [MulAction B.W B.UnitaryParameters]
  (hact : ∀ (w : B.W) (χ : B.UnitaryParameters), (w • χ).val.toMonoidHom = χ.val.weylCharacter w)
  (A : ∀ (w : B.W) (χ : B.UnitaryParameters), WeylIntertwiner χ.val (w • χ).val)
  (ha : ∀ (w : B.W) (χ : B.UnitaryParameters), HasUniformIntertwiningLimit R w χ.val (w • χ).val (A w χ))

def matrix (w : B.W) (χ : B.UnitaryParameters) : Module.End ℂ (Fixed H χ₀) :=
  transport e (χ := χ) (ψ := w • χ) (A w χ)

include he hI hC hact ha in
set_option maxHeartbeats 600000 in
theorem regular_matrix [Module.Finite ℂ (Fixed H χ₀)]
    (hP : UnramifiedPolynomialIntertwining R M RM) (w : B.W)
    (ℓ : Module.Dual ℂ (Fixed H χ₀)) (f : Fixed H χ₀) :
    (fun χ : B.UnitaryParameters => R.cNum χ.val w * ℓ (matrix e A w χ f)) ∈ laurent B := by
  obtain ⟨D, hD⟩ := hP w
  have hl := span_rows hI χ₀ ℓ
  induction hl using Submodule.span_induction with
  | zero => simp only [LinearMap.zero_apply, mul_zero]; exact (laurent B).zero_mem
  | add x y _ _ hx hy =>
    simp only [LinearMap.add_apply, mul_add]
    exact (laurent B).add_mem hx hy
  | smul a x _ hx =>
    simp only [LinearMap.smul_apply, mul_smul_comm]
    exact (laurent B).smul_mem hx a
  | mem l hl =>
    obtain ⟨κ, rfl⟩ := hl
    obtain ⟨m, a, t, x, h⟩ := hD.1 H κ
    let p (i : Fin m) (χ : B.UnitaryParameters) :=
      a i * (χ.val.toMonoidHom (t i) : ℂ) * row H χ₀ (x i) f
    suffices (fun χ : B.UnitaryParameters => R.cNum χ.val w * row H χ₀ κ
        (matrix e A w χ f)) = ∑ i, p i by
      rw [this]
      exact (laurent B).sum_mem fun i _ => (laurent B).mul_mem
        ((laurent B).mul_mem ((laurent B).algebraMap_mem (a i)) (monomial (t i)))
        ((laurent B).algebraMap_mem (row H χ₀ (x i) f))
    funext χ
    have heq := unique_limit hI hC (ha w χ) (radial_limit hI hD (hact w χ) χ.property)
    rw [← he (w • χ), Finset.sum_apply]
    change R.cNum χ.val w * ev (w • χ).val κ (sectionMap e (w • χ)
      (transport e (χ := χ) (ψ := w • χ) (A w χ) f)) = _
    rw [section_transport, heq, normalized, Representation.IntertwiningMap.smul_apply,
      map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (R.cNum_ne_zero χ.property w), one_mul]
    refine (h χ.val (w • χ).val (hact w χ) (sectionMap e χ f) (e χ f).property).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [p]
    rw [← he χ]
    rfl

omit [MulAction B.W B.UnitaryParameters] in
include hI hC in
/-- Transport along an arrow returning to the same parameter can be computed
using any uniform self-intertwiner for this Weyl element. -/
theorem return_arrow {χ ψ : B.UnitaryParameters} {w : B.W} (h : ψ = χ)
    {C : WeylIntertwiner χ.val ψ.val} {D : Endomorphism χ.val}
    (hc : HasUniformIntertwiningLimit R w χ.val ψ.val C)
    (hd : IsUniformlyNormalizedSelfIntertwiner R χ.val w D) (f : Fixed H χ₀) :
    sectionMap e χ (transport e (χ := χ) (ψ := ψ) C f) = D (sectionMap e χ f) := by
  subst ψ
  rw [section_transport, unique_limit hI hC hc (show HasUniformIntertwiningLimit R w χ.val χ.val D from hd.2)]

include he hI hC hact in
set_option maxHeartbeats 1500000 in
theorem interpolate [Finite B.W] [Module.Finite ℂ (Fixed H χ₀)]
    (hP : UnramifiedPolynomialIntertwining R M RM) (hG : UnramifiedIntertwiningGroupoid R M RM)
    (D : B.W → Endomorphism χ₀.val)
    (hD : ∀ w ∈ χ₀.val.stabilizer, IsUniformlyNormalizedSelfIntertwiner R χ₀.val w (D w))
    (L : Module.End ℂ (B.principalSeries χ₀.val))
    (hL : ∀ v ∈ Fixed H χ₀, L v ∈ Fixed H χ₀)
    (hcomm : ∀ w ∈ χ₀.val.stabilizer, ∀ v ∈ Fixed H χ₀, L (D w v) = D w (L v)) :
    ∃ (C : ∀ (w : B.W) (χ : B.UnitaryParameters), WeylIntertwiner χ.val (w • χ).val)
      (E : B.UnitaryParameters → Module.End ℂ (Fixed H χ₀)),
      (∀ (w : B.W) (χ : B.UnitaryParameters) f, B.IsStandardSphericalVector χ.val f →
        B.IsStandardSphericalVector (w • χ).val (C w χ f)) ∧
      (∀ w χ f, ∃ f', C w χ (sectionMap e χ f) = sectionMap e (w • χ) f' ∧
        C w χ (sectionMap e χ (E χ f)) = sectionMap e (w • χ) (E (w • χ) f')) ∧
      (∀ (ℓ : Module.Dual ℂ (Fixed H χ₀)) f, (fun χ => ℓ (E χ f)) ∈ laurent B) ∧
      ∀ f, sectionMap e χ₀ (E χ₀ f) = L (sectionMap e χ₀ f) := by
  obtain ⟨P, hp, hs, ho, hm⟩ := hG
  let C (w : B.W) (χ : B.UnitaryParameters) := P w χ.val (w • χ).val (hact w χ)
  have hc (w : B.W) (χ : B.UnitaryParameters) : HasUniformIntertwiningLimit R w χ.val
      (w • χ).val (C w χ) := hp _ _ _ _ χ.property
  let F := matrix e C
  have h1 (χ) : F 1 χ = 1 := by
    have heq : ∀ (ψ : B.UnitaryParameters) (h : ψ.val.toMonoidHom = χ.val.weylCharacter 1),
        ψ = χ → transport e (χ := χ) (ψ := ψ) (P 1 χ.val ψ.val h) = 1 := by
      intro ψ h hψ
      subst ψ
      rw [ho _ _ χ.property, transport_id]
    exact heq _ (hact 1 χ) (one_smul B.W χ)
  have hmul (w v χ) : F (w * v) χ = F w (v • χ) * F v χ := by
    dsimp only [F, matrix, C]
    have heq : ∀ (ψ : B.UnitaryParameters) (h : ψ.val.toMonoidHom = χ.val.weylCharacter (w * v)),
        ψ = w • v • χ → transport e (χ := χ) (ψ := ψ) (P (w * v) χ.val ψ.val h) =
          F w (v • χ) * F v χ := by
      intro ψ h hψ
      subst ψ
      rw [hm w v _ _ _ (hact w (v • χ)) (hact v χ) h χ.property]
      exact transport_comp e (χ := χ) (ψ := v • χ) (ξ := w • v • χ) _ _
    exact heq _ _ (mul_smul w v χ)
  let L' := (e χ₀).symm.toLinearMap.comp ((L.comp (sectionMap e χ₀)).codRestrict
    (Fixed H χ₀) (fun f => hL _ (e χ₀ f).property))
  have hL' (f) : sectionMap e χ₀ (L' f) = L (sectionMap e χ₀ f) := by
    simp only [sectionMap, L', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rfl
  have hcomm' (w) (hw : w • χ₀ = χ₀) : L' * F w χ₀ = F w χ₀ * L' := by
    have hw' : w ∈ χ₀.val.stabilizer := (hact w χ₀).symm.trans
      (congrArg (fun χ : B.UnitaryParameters => χ.val.toMonoidHom) hw)
    have hret (f) : sectionMap e χ₀ (F w χ₀ f) = D w (sectionMap e χ₀ f) :=
      return_arrow e hI hC hw (hc w χ₀) (hD w hw') f
    apply LinearMap.ext
    intro f
    apply section_inj e χ₀
    rw [Module.End.mul_apply, Module.End.mul_apply, hL', hret, hret, hL']
    exact hcomm w hw' _ (e χ₀ f).property
  obtain ⟨E, h0, hE, hLaur⟩ := equivariantInterpolation (laurent B) separates (stable hact)
    F h1 hmul (fun w => ⟨_, numerator R w, fun χ => R.cNum_ne_zero χ.property w,
      regular_matrix e he hI hC hact C hc hP w⟩) χ₀ L' hcomm'
  refine ⟨C, E, fun _ χ => hs _ _ _ _ χ.property, ?_, hLaur, by rw [h0]; exact hL'⟩
  intro w χ f
  refine ⟨F w χ f, (section_transport e (χ := χ) (ψ := w • χ) (C w χ) f).symm, ?_⟩
  rw [← Module.End.mul_apply, hE, Module.End.mul_apply]
  exact (section_transport e (χ := χ) (ψ := w • χ) (C w χ) _).symm

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
