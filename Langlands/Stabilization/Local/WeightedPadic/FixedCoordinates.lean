import Langlands.Stabilization.Local.WeightedPadic.BlockAssembly
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Finite coordinates for compact-open fixed vectors -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (P : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (τ : TemperedOmega.{u} M) (N : OpenSubgroup (rationalPoints X.G))

/-- Once flatness holds at one level it holds at every level inside the compact subgroup. -/
theorem FlatLevel.of_le_compact {P : SourceLevi X M} {N N' : OpenSubgroup (rationalPoints X.G)}
    (h : FlatLevel P N') (hn : N.toSubgroup ≤ P.L.chart.K) : FlatLevel P N := by
  intro k n m a u he
  apply h ⟨k.val * n.val, P.L.chart.K.mul_mem k.prop (hn n.prop)⟩ 1 m a u
  exact (mul_one _).trans he

namespace FixedBlock

/-- The submodule fixed by right translation at the level `N`. -/
def space : Submodule ℂ (sections P e τ 0) where
  carrier := {f | ∀ x (n : N), f.val (x * n.val) = f.val x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hf hg x n => congrArg₂ (· + ·) (hf x n) (hg x n)
  smul_mem' := fun c _ hf x n => congrArg (c • ·) (hf x n)

private theorem eval_subgroup (x : rationalPoints X.G) :
    ∃ H : OpenSubgroup (rationalPoints M.G), ∀ m ∈ H,
      inducingFactor P e 0 m = 1 ∧ x⁻¹ * P.L.chart.i m * x ∈ N := by
  have h0 (y : Λ) : phase y 0 = 1 := by
    change phase y (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = _
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hc : Continuous (fun m => x⁻¹ * P.L.chart.i m * x) :=
    (continuous_const.mul P.L.chart.i.continuous).mul continuous_const
  have hU := ((P.L.chart.smooth.isOpen_fiber (P.L.chart.root 1)).inter
    (N.isOpen.preimage hc)).mem_nhds (x := 1) ⟨rfl, by simp⟩
  obtain ⟨H, _, hH⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints M.G)).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ hU
  refine ⟨H, fun m hm => ⟨?_, (hH hm).2⟩⟩
  have he : P.L.chart.root m = P.L.chart.root 1 := (hH hm).1
  have hn : (P.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (P.L.chart.positive 1).ne'
  rw [inducingFactor, he, div_self hn, h0, one_mul]

/-- Evaluation on finitely many right cosets maps injectively into a finite
product of admissible fixed spaces of the inducing representation. -/
theorem finite_space (hP : ∀ g, ∃ (m : rationalPoints M.G) (a : P.L.chart.U) (k : P.L.chart.K),
    g = P.L.chart.i m * a.val * k.val) : FiniteDimensional ℂ (space P e τ N) := by
  let U := fun x : rationalPoints X.G => {k | x⁻¹ * k ∈ N}
  have ho (x) : IsOpen (U x) := N.isOpen.preimage (continuous_const.mul continuous_id)
  have hcov : (P.L.chart.K : Set (rationalPoints X.G)) ⊆ ⋃ x, U x := by
    intro k _
    exact Set.mem_iUnion.mpr ⟨k, by simp [U]⟩
  obtain ⟨S, hS⟩ := P.L.chart.compact.elim_finite_subcover U ho hcov
  choose H hH using eval_subgroup P e N
  let W := fun x : S => fixedVectors τ.π.representation (H x.val).toSubgroup
  have hval (f : space P e τ N) (x : S) : f.val.val x.val ∈ W x := by
    intro m
    change τ.π.representation m.val (f.val.val x.val) = _
    obtain ⟨hm, hj⟩ := hH x.val m.val m.property
    have he := f.prop x.val ⟨_, hj⟩
    change f.val.val (x.val * (x.val⁻¹ * P.L.chart.i m.val * x.val)) = _ at he
    rw [← mul_assoc, mul_inv_cancel_left] at he
    have ht := f.val.property.2 m.val 1 x.val
    rw [Subgroup.coe_one, mul_one, he, hm, one_smul] at ht
    exact ht.symm
  let ev : space P e τ N →ₗ[ℂ] ((x : S) → W x) :=
    { toFun := fun f x => ⟨_, hval f x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : ∀ x : S, Module.Finite ℂ (W x) := fun x => τ.admissible.2 (H x.val)
  refine Module.Finite.of_injective ev ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext y
  obtain ⟨m, a, k, rfl⟩ := hP y
  obtain ⟨x, hx, hj⟩ := Set.mem_iUnion₂.mp (hS k.prop)
  have hev : f.val.val x = g.val.val x := congrArg Subtype.val (congrFun he ⟨x, hx⟩)
  have hv (u : space P e τ N) : u.val.val k.val = u.val.val x := by
    have h : u.val.val (x * (x⁻¹ * k.val)) = u.val.val x := u.prop x ⟨_, hj⟩
    rwa [mul_inv_cancel_left] at h
  rw [f.val.prop.2, g.val.prop.2, hv f, hv g, hev]

/-- Full fixed spaces admit coordinates in universe zero, including in dimension zero. -/
theorem exists_euclidean (hP : ∀ g, ∃ (m : rationalPoints M.G) (a : P.L.chart.U) (k : P.L.chart.K),
    g = P.L.chart.i m * a.val * k.val) :
    ∃ (n : ℕ) (i : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] sections P e τ 0), FixedBlock P e τ N i := by
  let D := space P e τ N
  have : FiniteDimensional ℂ D := finite_space P e τ N hP
  let : Module.Free ℂ D := Module.Free.of_divisionRing ℂ D
  let n := Module.finrank ℂ D
  let f : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] D :=
    (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv.trans (Module.finBasis ℂ D).equivFun.symm
  refine ⟨n, D.subtype.comp f.toLinearMap, D.subtype_injective.comp f.injective, ?_⟩
  intro v
  constructor
  · rintro ⟨x, rfl⟩
    exact (f x).property
  · intro hv
    exact ⟨f.symm ⟨v, hv⟩, congrArg Subtype.val (f.apply_symm_apply ⟨v, hv⟩)⟩

end FixedBlock
end Langlands.Stabilization.Local.WeightedPadic
