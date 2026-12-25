import Langlands.Endoscopy.Weighted.WallRepresentative
import Langlands.Global.OrbitSection

/-! # Borel representatives and conjugation of the radical coordinate

Proof of `WallRepresentativeStatement`. The Borel section of the left coset map comes
from `Langlands.Global.WeilSiegel.exists_measurable_orbit_section`. At a coset with
chosen representative `m`, the radical coordinate is the base coordinate composed with
conjugation by `i(m)`, and the change of frame on vectors is `ξ(m) ρ(i(m⁻¹))`.
-/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

omit [IsTopologicalGroup G] [BorelSpace G] [IsTopologicalGroup M] in
/-- Conjugating the commutator coordinate at `m⁻¹ p m` by `i(m)` gives the commutator
coordinate at `p` of the conjugated radical element. -/
theorem commutator_levi_conj (p : Y) (m : M) (u : P.U)
    (hu : P.i m * u.val * (P.i m)⁻¹ ∈ P.U) :
    P.i m * (P.commutator (C.conj m p) u).val * (P.i m)⁻¹ =
      (P.commutator p ⟨P.i m * u.val * (P.i m)⁻¹, hu⟩).val := by
  have h1 := P.conj_U (C.conj m p) u
  have h2 : B.conj (P.i m * u.val * (P.i m)⁻¹) (P.j p) =
      B.right (P.j p) (P.commutator p ⟨P.i m * u.val * (P.i m)⁻¹, hu⟩).val :=
    P.conj_U p ⟨_, hu⟩
  rw [← P.conj_i, ← B.conj_mul] at h1
  have e : P.i m * u.val = P.i m * u.val * (P.i m)⁻¹ * P.i m := by group
  rw [e, B.conj_mul, h2] at h1
  simp only [TwistedSpace.conj] at h1
  rw [← B.commute, ← B.right_mul, ← B.right_mul] at h1
  have h3 : (P.commutator p ⟨_, hu⟩).val * P.i m = P.i m * (P.commutator (C.conj m p) u).val :=
    (B.right_bijective _).injective h1
  rw [← h3, mul_inv_cancel_right]

omit [IsTopologicalGroup M] in
/-- Conjugation by a Levi element normalizing the radical preserves the class of
radical Haar measure. -/
theorem quasiMeasurePreserving_levi_conj [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (hU : ∀ (m : M) (u : P.U), P.i m * u.val * (P.i m)⁻¹ ∈ P.U)
    (m : M) :
    QuasiMeasurePreserving
      (fun u : P.U => (⟨P.i m * u.val * (P.i m)⁻¹, hU m u⟩ : P.U)) P.du P.du := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  have hc (g : G) (h : ∀ u : P.U, g * u.val * g⁻¹ ∈ P.U) :
      Continuous fun u : P.U => (⟨g * u.val * g⁻¹, h u⟩ : P.U) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let e : P.U ≃ₜ* P.U :=
    { toFun := fun u => ⟨P.i m * u.val * (P.i m)⁻¹, hU m u⟩
      invFun := fun u => ⟨P.i m⁻¹ * u.val * (P.i m⁻¹)⁻¹, hU m⁻¹ u⟩
      left_inv := fun u => Subtype.ext (by simp [mul_assoc])
      right_inv := fun u => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u u' => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := hc _ (hU m)
      continuous_invFun := hc _ (hU m⁻¹) }
  have hac := Measure.absolutelyContinuous_isHaarMeasure (P.du.map e) P.du
  exact ⟨e.continuous.measurable, hac⟩

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

namespace Langlands.Endoscopy.Weighted.Unramified

open Langlands.Endoscopy.SimultaneousTransfer

universe t u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A closed subgroup of a second countable locally compact Hausdorff group has a Borel
choice of coset representatives. -/
theorem quotientBorelSection : QuotientBorelSectionStatement.{w} := by
  intro M _ _ _ _ _ _ _ _ A hA
  have : T2Space (LeftQuotient A) := leftQuotient_t2Space A hA
  obtain ⟨r, hr, hsec⟩ := Langlands.Global.WeilSiegel.exists_measurable_orbit_section
    (leftQuotientMap A) (leftQuotient_isOpenQuotientMap A).continuous
  exact ⟨r, hr, fun x => hsec x ((leftQuotient_isOpenQuotientMap A).surjective x)⟩

/-- Mutually inverse group elements act by mutually inverse endomorphisms. -/
private theorem rep_apply_apply {Γ : Type*} [Group Γ] {R V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] (ρ : Γ →* Module.End R V) {g g' : Γ} (hg : g * g' = 1)
    (w : V) : ρ g (ρ g' w) = w := by
  rw [← Module.End.mul_apply, ← map_mul, hg, map_one, Module.End.one_apply]

/-- The wall coordinates on the whole Levi quotient: conjugate the base coordinate by the
Borel representative and change the frame of vectors by the eigencharacter. -/
theorem conjugateWall : ConjugateWallStatement.{t, u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H F _ _ _ _ I _ S δ N χ hU n κ _
    Δ f s h η _ _ π hπ hcomm ρ v ξ hρ hξ hv hf hh
  obtain ⟨r, hr, hsec⟩ := quotientBorelSection M A N.D.l.closed
  let c : M → N.D.P.U → N.D.P.U := fun m u => ⟨N.D.P.i m * u.val * (N.D.P.i m)⁻¹, hU m u⟩
  have hc : Continuous fun q : M × N.D.P.U => c q.1 q.2 :=
    ((((map_continuous N.D.P.i).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      ((map_continuous N.D.P.i).comp continuous_fst).inv).subtype_mk fun q => hU q.1 q.2
  have hξ1 : ∀ m : M, (ξ m : F) * (ξ m⁻¹ : F) = 1 := fun m => by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hξ2 : ∀ m : M, (ξ m⁻¹ : F) * (ξ m : F) = 1 := fun m => by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hi1 : ∀ m : M, N.D.P.i m⁻¹ * N.D.P.i m = 1 := fun m => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hi2 : ∀ m : M, N.D.P.i m * N.D.P.i m⁻¹ = 1 := fun m => by
    rw [← map_mul, mul_inv_cancel, map_one]
  let τ : M → (κ → F) ≃ₗ[F] (κ → F) := fun m =>
    LinearEquiv.ofLinearMap ((ξ m : F) • ρ (N.D.P.i m⁻¹)) ((ξ m⁻¹ : F) • ρ (N.D.P.i m))
      (LinearMap.ext fun w => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
          rep_apply_apply ρ (hi1 m), hξ2, one_smul, LinearMap.id_apply])
      (LinearMap.ext fun w => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
          rep_apply_apply ρ (hi2 m), hξ1, one_smul, LinearMap.id_apply])
  have hτ : ∀ (m : M) (u : N.D.P.U), τ m (f (π (c m u))) = f (π u) := by
    intro m u
    rw [hf, hf]
    show (ξ m : F) • ρ (N.D.P.i m⁻¹) (ρ (c m u).val⁻¹ v) = ρ u.val⁻¹ v
    have hg : N.D.P.i m⁻¹ * (c m u).val⁻¹ = u.val⁻¹ * N.D.P.i m⁻¹ := by
      show N.D.P.i m⁻¹ * (N.D.P.i m * u.val * (N.D.P.i m)⁻¹)⁻¹ = u.val⁻¹ * N.D.P.i m⁻¹
      rw [map_inv]
      group
    rw [← Module.End.mul_apply, ← map_mul, hg, map_mul, Module.End.mul_apply, hv, map_smul,
      smul_smul, hξ1, one_smul]
  have hz : Measurable (Function.uncurry fun x u => π (c (r x) u)) :=
    hπ.measurable.comp (hc.measurable.comp (hr.prodMap measurable_id))
  refine ⟨η, inferInstance, inferInstance, fun x u => π (c (r x) u), fun x => τ (r x), hz,
    fun w => ?_, ae_of_all _ fun x => hπ.comp (N.D.P.quasiMeasurePreserving_levi_conj hU (r x)),
    ?_⟩
  · have hw : Continuous fun m : M => (ξ m : F) • ρ (N.D.P.i m⁻¹) w :=
      (Units.continuous_val.comp hξ).smul ((hρ w).comp continuous_inv)
    exact hw.measurable.comp hr
  · filter_upwards [hcomm] with b hb
    refine ae_of_all _ fun x => ?_
    obtain ⟨q, u, k⟩ := x
    have hq : cosetOrbit C (N.p b) (N.hl b) q = C.conj (r q) (N.p b) :=
      (congrArg (cosetOrbit C (N.p b) (N.hl b)) (hsec q)).symm
    refine ⟨?_, ?_⟩
    · show π (c (r q) (N.D.P.commutator (cosetOrbit C (N.p b) (N.hl b) q) u)) =
        Δ (χ b - 1) (π (c (r q) u))
      rw [hq, ← hb]
      exact congrArg π (Subtype.ext (N.D.P.commutator_levi_conj (N.p b) (r q) u (hU _ _)))
    · show h u.val = ‖τ (r q) (f (π (c (r q) u)))‖ ^ s
      rw [hh, hτ]

/-- Borel coset representatives and the conjugated wall coordinates. -/
theorem wallRepresentative : WallRepresentativeStatement.{t, u, v, w, z} :=
  ⟨quotientBorelSection, conjugateWall⟩

end Langlands.Endoscopy.Weighted.Unramified
