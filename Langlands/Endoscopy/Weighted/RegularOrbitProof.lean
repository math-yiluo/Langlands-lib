import Langlands.Endoscopy.Weighted.RegularOrbit
import Langlands.Endoscopy.Weighted.PairedToralLabelProof

/-! # Restricting the paired comparison to fixed regular orbits -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

private theorem fixed_iff {X Y U V : Type*} (p : X → U) (q : Y → V)
    (t : X → Y) (ht : Function.Surjective t) (j : U ≃ V)
    (hj : ∀ x, j (p x) = q (t x)) (a : X → X) (b : Y → Y)
    (he : ∀ x, t (a x) = b (t x)) (o : U) :
    (∀ x, p x = o → p (a x) = o) ↔ (∀ y, q y = j o → q (b y) = j o) := by
  rw [ht.forall]
  apply forall_congr'
  intro x
  rw [← he, ← hj, ← hj, j.injective.eq_iff, j.injective.eq_iff]

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {K k : Type*} [Field K] [Field k]
  {hK : ToralUnits ψ K} {hk : ToralUnits ψ k}
  {j : ToralOrbit A M.first K ≃ ToralOrbit B M.second K}

/-- A representative satisfying a pointwise property can be transported in either direction. -/
private theorem representative_iff (hj : MapsToralOrbits M hK j)
    (p : ToralPoint A K → Prop) (q : ToralPoint B K → Prop)
    (hp : ∀ X, p X ↔ q (toralTransport ψ K hK X)) (o : ToralOrbit A M.first K) :
    (∃ X, toralOrbit M.first X = o ∧ p X) ↔ ∃ Y, toralOrbit M.second Y = j o ∧ q Y := by
  rw [(toralTransport ψ K hK).surjective.exists]
  apply exists_congr
  intro X
  rw [← hj, j.injective.eq_iff, hp]

/-- All character valuation bounds descend along the comparison. -/
theorem MapsToralOrbits.inPiece_iff (hj : MapsToralOrbits M hK j)
    (P : GradedField K k) (hk : ToralUnits ψ k) (r : ℚ) (o : ToralOrbit A M.first K) :
    o.InPiece P r ↔ (j o).InPiece P r :=
  representative_iff hj (fun X => ∀ x, X x ∈ P.piece r) (fun Y => ∀ y, Y y ∈ P.piece r)
    (fun X => toralTransport_piece_iff P hK hk X r) o

/-- The equivalence on all orbits preserves ambient regularity. -/
theorem MapsToralOrbits.regular_iff (hj : MapsToralOrbits M hK j) (o : ToralOrbit A M.first K) :
    o.Regular ↔ (j o).Regular := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines ψ
  apply representative_iff hj ToralRegular ToralRegular _ o
  intro X
  unfold ToralRegular
  rw [σ.surjective.forall]
  exact forall_congr' fun i => not_congr (toralTransport_zero_iff hK X (hσ i))

/-- It suffices to check the change of coordinates on characters in the common lattice. -/
private theorem transport_changePoint (ρ : CommonAction ψ Γ) (h : ToralUnits ψ K)
    (γ : Γ) (s : K →ₗ[ℤ] K) (X : ToralPoint A K) :
    toralTransport ψ K h (changePoint (ρ.first γ).weightEquiv s X) =
      changePoint (ρ.second γ).weightEquiv s (toralTransport ψ K h X) := by
  ext x
  have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (firstLattice A).nsmul_relIndex_mem hx
  have hxy : ψ.pull (ratMap B.X (secondIndex ψ • x)) = ratMap A.X y := by
    rw [map_nsmul, map_nsmul]
    exact hy.symm
  have hγ : ψ.pull (ratMap B.X ((ρ.second γ).weightEquiv.symm (secondIndex ψ • x))) =
      ratMap A.X ((ρ.first γ).weightEquiv.symm y) := by
    have e := (ρ.compat γ⁻¹).2.2.1 (ratMap B.X (secondIndex ψ • x))
    rw [hxy, map_inv, map_inv] at e
    exact e.symm
  apply mul_left_cancel₀ h.2.1.ne_zero
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul,
    toralTransport_eval h _ hxy]
  change s (X ((ρ.first γ).weightEquiv.symm y)) =
    s (toralTransport ψ K h X ((ρ.second γ).weightEquiv.symm (secondIndex ψ • x)))
  rw [toralTransport_eval h X hγ]

/-- Fixedness of point orbits needs only the comparison over the point field. -/
theorem MapsToralOrbits.isFixedBy_iff (hj : MapsToralOrbits M hK j)
    (γ : Γ) (s : K →ₗ[ℤ] K) (o : ToralOrbit A M.first K) :
    o.IsFixedBy (ρ.first γ).weightEquiv s ↔ (j o).IsFixedBy (ρ.second γ).weightEquiv s :=
  fixed_iff (toralOrbit M.first) (toralOrbit M.second)
    (toralTransport ψ K hK) (toralTransport ψ K hK).surjective j hj
    (changePoint (ρ.first γ).weightEquiv s) (changePoint (ρ.second γ).weightEquiv s)
    (transport_changePoint ρ hK γ s) o

/-- Each depth uses its own additive change of values over the graded field. -/
theorem MapsLabelOrbits.isFixedBy_iff {f : LabelOrbit A M.first k ≃ LabelOrbit B M.second k}
    (hf : MapsLabelOrbits M hk f) (γ : Γ) (s : ℚ → k →ₗ[ℤ] k) (z : LabelOrbit A M.first k) :
    z.IsFixedBy (ρ.first γ).weightEquiv s ↔ (f z).IsFixedBy (ρ.second γ).weightEquiv s := by
  have ht : Function.Surjective (transportLabel ψ hk) :=
    List.map_surjective_iff.mpr (Function.surjective_id.prodMap (toralTransport ψ k hk).surjective)
  refine fixed_iff (labelOrbit M.first) (labelOrbit M.second) (transportLabel ψ hk) ht f hf
    (changeLabel (ρ.first γ).weightEquiv s) (changeLabel (ρ.second γ).weightEquiv s) ?_ z
  intro l
  simp [transportLabel, changeLabel, List.map_map, Function.comp_def, transport_changePoint ρ hk]

/-- Restrict both equivalences using regularity, valuation bounds and fixed point tests. -/
theorem regularOrbit.{g, u, v, xB, yB, iA, xA, yA, iB}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}} {ψ : Isogeny A B}
    {Γ : Type g} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {K : Type u} {k : Type v} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) :
    RegularOrbitStatement ρ M P hK hk := by
  intro j f hj hf
  exact ⟨hj.regular_iff, hj.inPiece_iff P hk, hj.isFixedBy_iff, hf.isFixedBy_iff⟩

end Langlands.Endoscopy.Weighted
