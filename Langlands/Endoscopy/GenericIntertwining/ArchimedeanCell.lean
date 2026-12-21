import Langlands.Endoscopy.GenericIntertwining.ArchimedeanConvergence

/-! # Smooth Whittaker functionals on the Jacquet convergence region -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {U : Subgroup G} {χ : U →* ℂˣ}
  {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ} {c : JacquetCell U}
  {ω : Module.Dual ℂ σ.Space} {ν : P.ComplexDual}

/-- Factorization of the Whittaker subgroup into the conjugated Levi part and
Jacquet domain. Conjugation by the Levi part preserves the domain measure. -/
structure CellAction (c : JacquetCell U) (χ : U →* ℂˣ) (V : Subgroup P.zeroLeviSubgroup)
    (ψ : V →* ℂˣ) where
  embed : V →* U
  rep : ∀ m, (embed m : G) = c.long * ((m : P.zeroLeviSubgroup) : G) * c.long⁻¹
  character : ∀ m, χ (embed m) = ψ m
  factor : ∀ u : U, ∃ m y, u = embed m * Subgroup.inclusion c.le y
  conjugate : V → c.domain → c.domain
  move : ∀ m n, Subgroup.inclusion c.le n * embed m = embed m * Subgroup.inclusion c.le (conjugate m n)
  preserves : ∀ m, MeasurePreserving (conjugate m) c.μ c.μ

namespace CellAction

omit [MeasurableSpace G] in
private theorem section_inv (F : P.normalizedInductionSmooth σ ν) (g : G) (m : P.zeroLeviSubgroup) :
    F.val (g * (m : G)⁻¹) = σ.action m (F.val g) := by
  let m' : P.coverM (MonoidHom.id G) := ⟨m, m.property⟩
  have h := F.property.2 g m'⁻¹ 0 1
  rw [P.coverA_id_zero, Subgroup.coe_one, mul_one, mul_one, inv_inv, map_zero, map_zero,
    Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at h
  exact h

variable (a : CellAction c χ V ψ)

include a in
private theorem kernel_move (hω : ∀ m : V, ∀ v, ω (σ.action m v) = (ψ m : ℂ) * ω v)
    (F : P.normalizedInductionSmooth σ ν) (u : U) (m : V) (n t : c.domain)
    (he : Subgroup.inclusion c.le n * u = a.embed m * Subgroup.inclusion c.le t) :
    integrand c χ ω (Ind P σ ν u F) n = (χ u : ℂ) * integrand c χ ω F t := by
  have hg : (n : G) * (u : G) = (a.embed m : G) * (t : G) := congrArg Subtype.val he
  have hx : (u : G)⁻¹ * ((n : G)⁻¹ * c.long) =
      ((t : G)⁻¹ * c.long) * ((m : P.zeroLeviSubgroup) : G)⁻¹ := by
    rw [← mul_assoc, ← mul_inv_rev, hg, a.rep]
    group
  have hc := congrArg χ he
  rw [map_mul, map_mul, a.character] at hc
  have hc' : (χ (Subgroup.inclusion c.le n) : ℂ) * (χ u : ℂ) =
      (ψ m : ℂ) * (χ (Subgroup.inclusion c.le t) : ℂ) := congrArg Units.val hc
  change ω (F.val ((u : G)⁻¹ * ((n : G)⁻¹ * c.long))) * _ = _
  rw [hx, section_inv, hω m, integrand]
  field_simp
  linear_combination -ω (F.val ((t : G)⁻¹ * c.long)) * hc'

variable [MeasurableMul c.domain] [c.μ.IsMulRightInvariant]

include a in
theorem integral_translate (hω : ∀ m : V, ∀ v, ω (σ.action m v) = (ψ m : ℂ) * ω v)
    (F : P.normalizedInductionSmooth σ ν) (hF : Integrable (integrand c χ ω F) c.μ) (u : U) :
    (∫ n, integrand c χ ω (Ind P σ ν u F) n ∂c.μ) =
      (χ u : ℂ) * ∫ n, integrand c χ ω F n ∂c.μ := by
  obtain ⟨m, y, hu⟩ := a.factor u
  let T := fun n => a.conjugate m n * y
  have hm : MeasurePreserving T c.μ c.μ :=
    (measurePreserving_mul_right c.μ y).comp (a.preserves m)
  have hmap : (∫ n, integrand c χ ω F (T n) ∂c.μ) = ∫ n, integrand c χ ω F n ∂c.μ := by
    have hmeas : AEStronglyMeasurable (integrand c χ ω F) (c.μ.map T) := by
      rw [hm.map_eq]; exact hF.aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable hmeas, hm.map_eq]
  rw [← hmap, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with n
  apply a.kernel_move hω F u m n (T n)
  rw [hu, ← mul_assoc, a.move, mul_assoc, ← map_mul]

/-- The absolutely convergent integral as a member of the Whittaker subspace. -/
def functional (a : CellAction c χ V ψ) (hω : ∀ m : V, ∀ v, ω (σ.action m v) = (ψ m : ℂ) * ω v)
    (hi : ∀ F : P.normalizedInductionSmooth σ ν, Integrable (integrand c χ ω F) c.μ) :
    Whittaker.functionals U χ (Ind P σ ν) :=
  ⟨{ toFun := fun F => ∫ n, integrand c χ ω F n ∂c.μ
     map_add' := by
       intro F H
       rw [← integral_add (hi F) (hi H)]
       apply integral_congr_ae
       filter_upwards with n
       simp only [integrand, Submodule.coe_add, Pi.add_apply, map_add, add_mul]
     map_smul' := by
       intro z F
       rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
       apply integral_congr_ae
       filter_upwards with n
       simp only [integrand, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, smul_eq_mul,
         mul_assoc] },
   fun u F => a.integral_translate hω F (hi F) u⟩

variable {δ : P.ComplexDual} {A : Set ℂ}

include a in
theorem exists_on_region (hω : ∀ m : V, ∀ v, ω (σ.action m v) = (ψ m : ℂ) * ω v)
    (ho : IsOpen A) (hi : ∀ z ∈ A, ∀ F : P.normalizedInductionSmooth σ (ν + z • δ),
      Integrable (integrand c χ ω F) c.μ) :
    ∃ Ω : ∀ z : ℂ, Whittaker.functionals U χ (Ind P σ (ν + z • δ)),
      (∀ z ∈ A, ∀ F, (∫ n, integrand c χ ω F n ∂c.μ) = (Ω z).val F) ∧
      ∀ f, Flat σ (fun z => ν + z • δ) f → AnalyticOnNhd ℂ (fun z => (Ω z).val (f z)) A := by
  classical
  let Ω := fun z : ℂ => if hz : z ∈ A then a.functional hω (hi z hz) else 0
  have hΩ (z : ℂ) (hz : z ∈ A) (F : P.normalizedInductionSmooth σ (ν + z • δ)) :
      (∫ n, integrand c χ ω F n ∂c.μ) = (Ω z).val F := by
    dsimp only [Ω]
    rw [dite_eq_left hz]
    rfl
  refine ⟨Ω, hΩ, ?_⟩
  intro f hf z hz
  apply (hf.analytic_jacquet ho (fun t ht => hi t ht (f t)) z hz).congr
  filter_upwards [ho.mem_nhds hz] with t ht
  exact hΩ t ht (f t)

include a in
theorem exists_continues (hω : ∀ m : V, ∀ v, ω (σ.action m v) = (ψ m : ℂ) * ω v)
    (ho : IsOpen A) (hc : IsPreconnected A) (hz : 0 ∈ A)
    (hi : ∀ z ∈ A, ∀ F : P.normalizedInductionSmooth σ (ν + z • δ),
      Integrable (integrand c χ ω F) c.μ) :
    ∃ Ω, Continues c χ σ (fun z => ν + z • δ) ω Ω A A := by
  obtain ⟨Ω, hΩ, ha⟩ := a.exists_on_region hω ho hi
  exact ⟨Ω, hz, hc, ho, Set.Subset.rfl, ho, ⟨0, hz⟩, fun z h F => ⟨hi z h F, hΩ z h F⟩, ha⟩

end CellAction

/-- The continuation is unique throughout its connected domain if the two
initial open regions overlap. -/
theorem Continues.unique {p : ℂ → P.ComplexDual} {D A B : Set ℂ}
    {Ω Ω' : ∀ z, Whittaker.functionals U χ (Ind P σ (p z))}
    (h : Continues c χ σ p ω Ω D A) (h' : Continues c χ σ p ω Ω' D B)
    (ho : (A ∩ B).Nonempty) {s : ℂ} (hs : s ∈ D) : Ω s = Ω' s := by
  obtain ⟨z, hz⟩ := ho
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  let f := fun t => flatTransport σ (p s) (p t) F
  have hf : Flat σ p f := fun t k hk =>
    (flatTransport_compact σ _ (p t) F ⟨k, hk⟩).trans (flatTransport_compact σ _ (p 0) F ⟨k, hk⟩).symm
  have he : (Ω s).val (f s) = (Ω' s).val (f s) := by
    apply (h.analytic f hf).eqOn_of_preconnected_of_eventuallyEq
      (h'.analytic f hf) h.connected (h.region hz.1) _ hs
    filter_upwards [(h.openRegion.inter h'.openRegion).mem_nhds hz] with t ht
    exact (h.integral t ht.1 (f t)).2.symm.trans (h'.integral t ht.2 (f t)).2
  simpa only [f, flatTransport_self] using he

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
