import Langlands.Endoscopy.Classification.LocalPrincipalAdaptedNorm

/-! # Adaptation by restriction of ambient matching data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor Principal
open scoped PointInstances
universe u g r m n

variable {F : Type u} [Field F]

namespace RootLine

/-- Rescale the root norms in the common splitting field. -/
def scaledNorm (L : RootLine F) (b : Fˣ) (α : L.D.X) : L.D.Kˣ :=
  L.D.z α * (Units.map (algebraMap F L.D.K).toMonoidHom b) ^ L.weight α

theorem scaledNorm_val (L : RootLine F) (b : Fˣ) (α : L.D.X) :
    (L.scaledNorm b α : L.D.K) =
      (L.D.z α : L.D.K) * (algebraMap F L.D.K (b : F)) ^ L.weight α := by
  simp [scaledNorm]

/-- A regular scalar on the line gives actual restricted roots. -/
def scaled (L : RootLine F) (b : Fˣ) (hr : ∀ α ∈ L.D.R,
    rootArgument (L.D.b α) (L.D.s α) (L.scaledNorm b α) (L.D.a α) ≠ 0) :
    RestrictedRoots F :=
  { L.D with
    z := L.scaledNorm b
    norm_galois := by
      intro σ α hα
      rw [scaledNorm_val, scaledNorm_val, L.D.norm_galois σ α hα, L.invariant σ α hα,
        map_mul, map_zpow₀, σ.commutes]
    norm_neg := by
      intro α hα
      unfold scaledNorm
      rw [L.D.norm_neg α hα, L.opposite α hα, zpow_neg, mul_inv]
    regular := hr }

/-- The original product uses the identity scalar. -/
theorem displays_initial (L : RootLine F) :
    L.Displays 1 (RestrictedRoots.product (D := L.D) (χ := L.χ) L.datum) := by
  refine ⟨Equiv.refl _, fun O => ⟨(TransferFactor.rootField L.D.ρ (L.D.rep O)).val,
    rfl, rfl, ?_, rfl, ?_⟩⟩
  · change (L.D.z (L.D.rep O) : L.D.K) = _
    simp
  · intro t
    exact ⟨(TransferFactor.mem_rootField_iff L.D.ρ (L.D.rep O) _).mp t.val.property, rfl⟩

/-- The product of the rescaled restricted roots has the required display. -/
theorem displays_scaled (L : RootLine F) (b : Fˣ) (hr : ∀ α ∈ L.D.R,
    rootArgument (L.D.b α) (L.D.s α) (L.scaledNorm b α) (L.D.a α) ≠ 0) :
    L.Displays b (RestrictedRoots.product (D := L.scaled b hr) (χ := L.χ) L.datum) := by
  refine ⟨Equiv.refl _, fun O => ⟨(TransferFactor.rootField L.D.ρ (L.D.rep O)).val,
    rfl, rfl, L.scaledNorm_val b _, rfl, ?_⟩⟩
  intro t
  exact ⟨(TransferFactor.mem_rootField_iff L.D.ρ (L.D.rep O) _).mp t.val.property, rfl⟩

private theorem transport_refl (r : RootTerm F) : Bifactor.Transport r r := by
  refine ⟨AlgEquiv.refl, rfl, rfl, rfl, rfl, fun x y h => ?_⟩
  exact congrArg r.χ (Units.ext h)

/-- The omitted orbits have trivial character on their entire root fields. -/
theorem zero_restriction (L : RootLine F) (b : Fˣ) (R : RootProduct F)
    (e : L.D.Orbit ≃ R.Orbit) (he : ∀ O, L.AtRoot (L.D.rep O) b (R.term (e O))) :
    Bifactor.RootRestriction (L.zeroProduct R e) R ∧ (L.zeroProduct R e).deltaII = R.deltaII := by
  let i : (L.zeroProduct R e).Orbit ↪ R.Orbit :=
    ⟨fun O => e O.val, fun _ _ h => Subtype.ext (e.injective h)⟩
  have trivial : ∀ j ∉ Set.range i, (R.term j).χ = 1 := by
    intro j hj
    obtain ⟨O, rfl⟩ := e.surjective j
    have hα := L.D.rep_mem O
    have hn : ¬TransferFactor.IsSymmetric L.D.ρ (L.D.rep O) := by
      rintro ⟨σ, hσ⟩
      have hw := L.invariant σ _ hα
      rw [hσ, L.opposite _ hα] at hw
      exact hj ⟨⟨O, by omega⟩, rfl⟩
    obtain ⟨_, _, _, _, _, hc⟩ := he O
    ext t : 1
    exact (hc t).2.trans (L.minimal _ hα hn _ (hc t).1)
  constructor
  · exact ⟨i, fun O => transport_refl _, id, fun _ => rfl,
      fun j _ => .inl (trivial j.val j.property), fun _ h => (h rfl).elim⟩
  · refine Fintype.prod_of_injective i i.injective (fun O => (R.term (i O)).value)
      (fun j => (R.term j).value) ?_ (fun _ => rfl)
    intro j hj
    unfold RootTerm.value
    rw [trivial j hj]
    rfl

end RootLine

private def identityMap {Γ U S : Type*} [Group Γ] [CommGroup U] [CommGroup S]
    (C : TorusComplex Γ U S) : C.Map C where
  f₀ := MonoidHom.id _
  f₁ := MonoidHom.id _
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h := h

private theorem boundary_one {Γ U S : Type*} [Group Γ] [CommGroup U] [CommGroup S]
    (C : TorusComplex Γ U S) : C.boundary 1 = 1 := by
  apply Prod.ext
  · funext σ
    simp [TorusComplex.boundary]
  · exact map_one C.d

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem pairing_refl (p : PairingTerm F) : Bifactor.PairingRestriction p p := by
  refine ⟨identityMap p.X, identityMap p.Y, fun _ _ _ _ => rfl, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · rw [boundary_one, mul_one]; rfl
  · rw [boundary_one, mul_one]; rfl

private theorem normalized_ratio {a b c d : ℂˣ} {z : ℂ}
    (ha : (a : ℂ) = z * (c : ℂ)) (hb : (b : ℂ) = z * (d : ℂ)) :
    a * b⁻¹ = c * d⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ha, hb]
  ac_rfl

/-- Restrict the matching datum to the given list of rational matches. -/
theorem adaptedNorm : AdaptedNormStatement.{u,g,r,m,n} := by
  intro F _ _ _ _ _
  refine ⟨RootLine.zero_restriction, ?_⟩
  intro G H _ _ _ _ _ _ α P E S N M U V θ J K τ C R δ D D' hR hL hi hj ha hb
  have mem (x : R.source) : C.e.symm x.val.point ∈ N.locus E δ.val := by
    by_contra hn
    have he := hR x
    rw [NormData.extend, dite_eq_right hn, mul_zero] at he
    exact (R.factor x.val).ne_zero he
  let pair : R.source → N.Pairs E := fun x => ⟨(δ.val, C.e.symm x.val.point), mem x⟩
  let B : Bifactor F R.source := {
    roots := fun x => M.factors.relative.roots (pair x)
    cycles := fun x y => M.factors.relative.cycles (pair x) (pair y) }
  have display (x : R.source) : ∃ (L : RootLine F) (b : Fˣ) (e : L.D.Orbit ≃ (B.roots x).Orbit),
      ∀ O, L.AtRoot (L.D.rep O) b ((B.roots x).term (e O)) := hL x (mem x)
  choose L b e he using display
  let small : Bifactor F R.source := {
    roots := fun x => (L x).zeroProduct (B.roots x) (e x)
    cycles := B.cycles }
  refine ⟨hi, hj, ha, hb, small, B, ?_, fun x =>
    ((L x).zero_restriction (b x) (B.roots x) (e x) (he x)).1, fun _ _ => pairing_refl _⟩
  have eval (x : R.source) : (R.factor x.val : ℂ) = N.twistRoot * M.factors.Δ (pair x) := by
    rw [hR, NormData.extend, dite_eq_left (mem x)]
  intro x y
  exact (normalized_ratio (eval x) (eval y)).trans (M.factors.ratio (pair x) (pair y))

end Langlands.Endoscopy.Classification.PrincipalCuts
