import Langlands.Endoscopy.Weighted.RootParameter
import Langlands.Endoscopy.Weighted.RootOrbitNorm

/-! # Coset representatives for the induced root parameter -/
noncomputable section
open Filter
open scoped Classical Topology
namespace Langlands.Endoscopy.Weighted.RootParameter
open LocalClassField Principal RootOrbitUnits

variable {F Ω L : Type} {W : Type*} [Field F] [Field Ω] [Field L] [Algebra F L] [Algebra F Ω]
  [Group W] {p : W →* Gal(Ω/F)} {j : L →ₐ[F] Ω}

section
variable [FiniteDimensional F L]

theorem galois_lc (i : L →ₐ[F] Ω) :
    IsLocallyConstant (fun σ : Gal(Ω/F) => σ.symm.toAlgHom.comp i) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : Gal(Ω/F) => σ * τ⁻¹) from continuous_const.mul continuous_inv)
  have hσ : σ ∈ (fun τ : Gal(Ω/F) => σ * τ⁻¹) ⁻¹' (i.fieldRange.fixingSubgroup : Set Gal(Ω/F)) := by
    simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  exact AlgHom.ext fun u => σ.eq_symm_apply.mpr
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht (i u) ⟨u, rfl⟩)

theorem exists_back [Normal F Ω] (hp : DenseRange p) (i k : L →ₐ[F] Ω) :
    ∃ w, back p w i = k := by
  obtain ⟨σ, hs⟩ := GroupScheme.WeilGm.embeddingActionTransitive F L Ω i k
  exact hp.exists_mem_open ((galois_lc i).isOpen_fiber k) ⟨σ⁻¹, hs⟩

end

/-- Representatives for the right cosets of the embedding stabilizer. -/
structure Transversal (p : W →* Gal(Ω/F)) (j : L →ₐ[F] Ω) where
  rep : (L →ₐ[F] Ω) → W
  image : ∀ i, back p (rep i) j = i

namespace Transversal
variable (t : Transversal p j)

/-- The subgroup element in the relation `rep i * w = step w i * rep (back p w i)`. -/
def step (w : W) (i : L →ₐ[F] Ω) : stabilizer p j :=
  ⟨t.rep i * w * (t.rep (back p w i))⁻¹, by
    change back p _ j = j
    rw [back_mul, back_mul, t.image]
    exact (congrArg (back p (t.rep (back p w i))⁻¹) (t.image _)).symm.trans
      (by rw [← back_mul, mul_inv_cancel, back_one])⟩

theorem step_mul (v w : W) (i : L →ₐ[F] Ω) :
    t.step (v * w) i = t.step v i * t.step w (back p v i) := by
  apply Subtype.ext
  simp only [step, Subgroup.coe_mul, back_mul]
  group

variable [TopologicalSpace W] (χ : stabilizer p j →ₜ* ℂˣ)

def cochain (w : W) : RootParameter p L := axis.symm fun i => χ (t.step w i)

theorem cochain_mul (v w : W) :
    t.cochain χ (v * w) = t.cochain χ v * v • t.cochain χ w := by
  apply ext
  intro i
  change χ (t.step (v * w) i) = χ (t.step v i) * χ (t.step w (back p v i))
  rw [step_mul, map_mul]

theorem cochain_stabilizer (v : stabilizer p j) : axis (t.cochain χ v.val) j = χ v := by
  let u : stabilizer p j := ⟨t.rep j, t.image j⟩
  have he : t.step v.val j = u * v * u⁻¹ := by
    apply Subtype.ext
    change t.rep j * v.val * (t.rep (back p v.val j))⁻¹ = _
    rw [show back p v.val j = j from v.property]
    rfl
  change χ (t.step v.val j) = χ v
  rw [he, map_mul, map_mul, map_inv, mul_comm (χ u), mul_inv_cancel_right]

variable [FiniteDimensional F L] [IsTopologicalGroup W] (hc : Continuous p)

include hc in
theorem continuous_step (i : L →ₐ[F] Ω) : Continuous (fun w => t.step w i) := by
  have hr : IsLocallyConstant (fun w => t.rep (back p w i)) :=
    ((galois_lc i).comp_continuous hc).comp t.rep
  exact ((continuous_const.mul continuous_id).mul hr.continuous.inv).subtype_mk _

include hc in
theorem cycle : (complexOf p L).IsCycle (t.cochain χ, 1) := by
  refine ⟨?_, t.cochain_mul χ, fun _ => Subsingleton.elim _ _⟩
  change Continuous (fun w i => χ (t.step w i))
  exact continuous_pi fun i => χ.continuous.comp (t.continuous_step hc i)

include hc in
theorem value_cochain (ρ : Lˣ →* TopologicalAbelianization (stabilizer p j)) (a : Lˣ) :
    value j ρ a (t.cochain χ, 1) = abelianizationLift χ (ρ a) := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective _ (ρ a)
  rw [value_eq j ρ (t.cycle χ hc) a v hv, ← hv]
  exact t.cochain_stabilizer χ v

end Transversal
section Signed
variable {K : Type} [NormedField K] [Algebra F K] {τ : Gal(K/F)} {g : Gauge τ Ω}
  {k : K →ₐ[F] Ω}

/-- The representatives for the negative roots are obtained by left multiplication
by the chosen sign reversal. -/
structure Signed (p : W →* Gal(Ω/F)) (k : K →ₐ[F] Ω) (g : Gauge τ Ω) extends Transversal p k where
  reversal : W
  reverse : back p reversal k = k.comp τ.toAlgHom
  rep_flip : ∀ i ∈ g.pos, rep (i.comp τ.toAlgHom) = reversal * rep i

theorem exists_signed [FiniteDimensional F K] [Normal F Ω] (hp : DenseRange p)
    (k : K →ₐ[F] Ω) (g : Gauge τ Ω) (hτ : Function.Involutive τ) : Nonempty (Signed p k g) := by
  choose r hr using exists_back hp k
  let w₀ := r (k.comp τ.toAlgHom)
  let r' := fun i : K →ₐ[F] Ω => if i ∈ g.pos then r i else w₀ * r (i.comp τ.toAlgHom)
  have hi (i : K →ₐ[F] Ω) : (i.comp τ.toAlgHom).comp τ.toAlgHom = i :=
    AlgHom.ext fun x => congrArg i (hτ x)
  have hw : back p w₀ k = k.comp τ.toAlgHom := hr _
  refine ⟨⟨⟨r', ?_⟩, w₀, hw, ?_⟩⟩
  · intro i
    dsimp only [r']
    split
    · exact hr _
    rw [back_mul, hw]
    exact (congrArg (fun j => AlgHom.comp j τ.toAlgHom) (hr (i.comp τ.toAlgHom))).trans (hi i)
  · intro i h
    simp [r', g.flip, h, hi]

end Signed
end Langlands.Endoscopy.Weighted.RootParameter
