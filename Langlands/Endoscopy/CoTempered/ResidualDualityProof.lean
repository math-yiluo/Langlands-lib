import Langlands.Endoscopy.CoTempered.ResidualDuality
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Weil.Representation.OperationClosureProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.Representation.Category.FiniteIndexSemisimplicity

/-! # Self-duality by character comparison in common coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure Matrix

universe u g r i o t v k

section
variable {Γ : Type t} [Group Γ] {n : ℕ} (ρ : Γ →* ComplexGL n)

private theorem dual_of_trace (C : ConjugationData Γ)
    (hs : (matrixObject ρ).representation.IsSemisimpleRepresentation)
    (h : ∀ z, trace (ρ z).val = trace (ρ ((C.c z)⁻¹)).val) : IsConjugateSelfDual C ρ := by
  let R : Representation ℂ Γ (Fin n → ℂ) := (matrixObject ρ).representation
  let S : Representation ℂ Γ (Fin n → ℂ) := R.comp C.c.toMonoidHom
  have hs' : R.IsSemisimpleRepresentation := hs
  have hS : S.IsSemisimpleRepresentation := by
    refine ⟨fun X => ?_⟩
    let Y : Subrepresentation R := ⟨X.toSubmodule, fun g _ hx => by
      obtain ⟨z, rfl⟩ := C.c.surjective g
      exact X.apply_mem_toSubmodule z hx⟩
    obtain ⟨Z, hZ⟩ := exists_isCompl Y
    let Z' : Subrepresentation S :=
      ⟨Z.toSubmodule, fun g _ hx => Z.apply_mem_toSubmodule (C.c g) hx⟩
    have hcompl : IsCompl Y.toSubmodule Z.toSubmodule := FiniteIndexSemisimplicity.isCompl_toSubmodule hZ
    exact ⟨Z', FiniteIndexSemisimplicity.isCompl_of_isCompl_toSubmodule
      hcompl⟩
  have hchar : S.character = R.dual.character := by
    funext z
    rw [Representation.char_dual]
    change LinearMap.trace ℂ _ (toLin' (ρ (C.c z)).val) = LinearMap.trace ℂ _ (toLin' (ρ z⁻¹).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h z⁻¹, map_inv C.c, inv_inv]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hS
    ((Langlands.Weil.OperationClosure.semisimple_dual_iff R).mpr hs') hchar
  let B : LinearMap.BilinForm ℂ (Fin n → ℂ) := e.toLinearEquiv.toLinearMap
  refine (conjugateDualityPairing Γ C n ρ).mpr ⟨B, ?_, ?_⟩
  · exact (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot (B := B)).mpr
      (LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective)
  · intro z x y
    change B (S z x) (R z y) = B x y
    have he : B (S z x) = R.dual z (B x) := LinearMap.congr_fun (e.isIntertwining' z) x
    rw [he]
    change B x (R z⁻¹ (R z y)) = B x y
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end

section
variable {Γ : Type t} [Group Γ] {n : ℕ} {ρ : Γ →* ComplexGL n}

private theorem trace_of_parity {C : ConjugationData Γ} {ε : ℂ} (hρ : HasParity C ρ ε)
    (z : Γ) : trace (ρ z).val = trace (ρ ((C.c z)⁻¹)).val := by
  obtain ⟨B,hB,_⟩ := hρ.2
  obtain ⟨A,hA⟩ := (conjugateDualityPairing Γ C n ρ).mpr ⟨B,hB⟩
  rw [← trace_units_conj A, hA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

private theorem trace_inner (ρ : Γ →* ComplexGL n) (a z : Γ) :
    trace (ρ (a⁻¹ * z * a)).val = trace (ρ z).val := by
  rw [map_mul, map_mul, map_inv]
  exact Matrix.trace_units_conj' (ρ a) (ρ z).val

end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (c : Option (QuadraticWeilLift F E)) {n : ℕ}

private def invArg (z : weilSubgroup F E × SL₂) :=
  (((weilAction c).prodTrivial SL₂).c z)⁻¹

private theorem trace_reflect (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (z : weilSubgroup F E × SL₂) : character (reflect c φ) z = character φ (invArg c z) := by
  cases c with
  | none =>
    change trace ((φ.val z)⁻¹).val.transpose = trace (φ.val z⁻¹).val
    rw [trace_transpose, map_inv]
  | some s =>
    change trace ((φ.val (s.action z.1, z.2))⁻¹).val.transpose =
      trace (φ.val ((s.action z.1, z.2)⁻¹)).val
    rw [trace_transpose, map_inv]

private theorem trace_invol (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (z : weilSubgroup F E × SL₂) : character φ (invArg c (invArg c z)) = character φ z := by
  let C := (weilAction c).prodTrivial SL₂
  change trace (φ.val (C.c (C.c z)⁻¹)⁻¹).val = trace (φ.val z).val
  rw [map_inv C.c, inv_inv, C.twice]
  exact trace_inner φ.val C.d z

private theorem paired_trace {a : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) a)
    (φ : LRep nonarchimedean (weilSubgroup F E) n) (m : Multiset (Piece F E))
    (hφ : Realizes φ (⟨a,τ⟩ ::ₘ paired c m)) (z : weilSubgroup F E × SL₂)
    (hτ : character τ z = character τ (invArg c z)) :
    character φ z = character φ (invArg c z) := by
  have blocks (t : weilSubgroup F E × SL₂) : character φ t =
      ((⟨a, τ⟩ ::ₘ paired c m).map fun x => character x.2 t).sum := by
    obtain ⟨r, v, hv, e, g, hg⟩ := hφ
    let M := blockDiagonal' fun i => ((v i).2.val t).val
    have hreindex : trace (reindex e e M) = trace M :=
      Equiv.sum_comp e.symm (fun i => M i i)
    rw [character, ← trace_units_conj g, hg, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, hreindex, trace_blockDiagonal', ← hv, Multiset.map_map]
    rfl
  rw [blocks, blocks]
  simp only [paired, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, trace_reflect, trace_invol, hτ]
  rw [add_comm ((m.map fun x => character x.2 z).sum)]

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {X : StarFactors.{u}}
  {b : V ≃ₜ* Langlands.Weil.Local.localWeilGroup X.F}

private theorem unitary_move {q : Quadratic V} {n : ℕ} (e : StarCoordinates X (.unitary q n) b)
    (s : QuadraticWeilLift X.F X.E) : ∃ u : q.val.ker, ∀ w : q.val.ker,
      e.move (u⁻¹ * ((quadraticAction q).c ((w,1),1)).1.1 * u) = s.action (e.move w) := by
  let z := q.property.2.1.choose
  have hmove (w : q.val.ker) : (e.move w).val = b w.val := e.agrees w
  have hout : b z ∉ weilSubgroup X.F X.E := by
    intro hz
    obtain ⟨w,hw⟩ := e.move.surjective ⟨b z,hz⟩
    have he : w.val = z := b.injective ((hmove w).symm.trans (congrArg Subtype.val hw))
    exact q.property.2.1.choose_spec (show q.val z = 1 by rw [← he]; exact w.property)
  let s₀ : QuadraticWeilLift X.F X.E := ⟨s.degree,b z,hout⟩
  obtain ⟨a,ha⟩ := s₀.exists_translate s
  obtain ⟨u,hu⟩ := e.move.surjective a
  refine ⟨u,fun w => ?_⟩
  rw [map_mul, map_mul, map_inv, hu, ← ha, s₀.translate_action]
  congr 2
  apply Subtype.ext
  rw [hmove, QuadraticWeilLift.action_val, hmove]
  change b ((MulAut.conjNormal z).symm w).val = (b z)⁻¹ * b w.val * b z
  rw [MulAut.conjNormal_symm_apply, map_mul, map_mul, map_inv]

private theorem fits_trace {G : Index (Quadratic V)} (e : StarCoordinates X G b)
    (he : G.extension = none ↔ X.lift = none)
    (ρ : AHom nonarchimedean G.Weil G.degree) (hρ : G.Fits ρ)
    (w : G.Weil) (d a : SL₂) :
    trace (ρ ((w,d),a)).val = trace (ρ ((e.move.symm (((weilAction X.lift).c (e.move w))⁻¹),
      d⁻¹),a⁻¹)).val := by
  cases G with
  | oddSO n | sp n | evenO n _ _ =>
    rw [he.mp rfl, map_inv e.move.symm]
    change trace (ρ ((w,d),a)).val = trace (ρ (((e.move.symm (e.move w))⁻¹,d⁻¹),a⁻¹)).val
    rw [e.move.symm_apply_apply]
    exact trace_of_parity hρ.1 ((w,d),a)
  | unitary q n =>
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp (mt he.mpr (by simp [Index.extension]))
    obtain ⟨u,hu⟩ := unitary_move e s
    let z := ((w,d),a)
    let y := ((u,(1 : SL₂)),(1 : SL₂))
    rw [hs]
    refine (trace_of_parity hρ ((w,d),a)).trans ?_
    change trace (ρ ((quadraticAction q).c z)⁻¹).val =
      trace (ρ ((e.move.symm (s.action (e.move w))⁻¹, d⁻¹),a⁻¹)).val
    erw [← hu, map_inv e.move.symm, e.move.symm_apply_apply]
    symm
    convert trace_inner ρ y ((quadraticAction q).c z)⁻¹ using 4
    change ((_,d⁻¹),a⁻¹) = ((u,(1 : SL₂)),(1 : SL₂))⁻¹ *
      (((((quadraticAction q).c ((w,1),1)).1.1,d),a))⁻¹ * ((u,(1 : SL₂)),(1 : SL₂))
    simp [mul_assoc]

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {X : StarFactors.{u}} {b : V ≃ₜ* Langlands.Weil.Local.localWeilGroup X.F}

private theorem key_trace (x : Key K) (e : StarCoordinates X x.G b)
    (he : K = none ↔ X.lift = none) (ψ : ARep nonarchimedean x.G.Weil x.G.degree)
    (hψ : aClassOf ψ = x.ψ.val) (w : x.G.Weil) (d a : SL₂) :
    trace (ψ.val ((w,d),a)).val = trace (ψ.val ((e.move.symm (((weilAction X.lift).c (e.move w))⁻¹),
      d⁻¹),a⁻¹)).val := by
  obtain ⟨ρ,hρ,hfit⟩ := x.ψ.property
  obtain ⟨P,hP⟩ := Quotient.exact (hψ.trans hρ.symm)
  have h (z : ASource nonarchimedean x.G.Weil) : trace (ψ.val z).val = trace (ρ.val z).val := by
    have hp : P.val * (ψ.val z).val = (ρ.val z).val * P.val := congrArg Units.val (hP z)
    rw [← trace_units_conj P, hp, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h,h]
  exact fits_trace e (by rw [x.field_eq]; exact he) ρ.val hfit w d a

end

/-- The pairing is recovered from the two classical parameter classes and the
paired summands in the standard parameter. -/
theorem residualDuality : ResidualDualityStatement.{u,g,r,i,o,t,v,k} := by
  intro V _ _ K B x p D T hA hL τ₀ e a φτ₀ hτ₀ m hφ
  constructor
  · apply dual_of_trace _ _ hA
    rintro ⟨⟨w,d⟩,a⟩
    obtain ⟨ψ,hψ,htr⟩ := T.inducingParam
    obtain ⟨w,rfl⟩ := T.field₀.move.surjective w
    have h := key_trace p.residual T.field₀ T.extension ψ hψ w d a
    rw [htr, htr, T.field₀.move.apply_symm_apply] at h
    exact h
  · apply dual_of_trace _ _ hL
    intro z
    apply paired_trace D.factors.lift φτ₀ D.factors.φπ₀ m hφ z
    obtain ⟨w,d⟩ := z
    obtain ⟨ψ,hψ,htr⟩ := hτ₀
    obtain ⟨w,rfl⟩ := e.move.surjective w
    have h := key_trace τ₀ e T.extension ψ hψ w d 1
    rw [htr, htr, e.move.apply_symm_apply] at h
    exact h

end Langlands.Endoscopy.CoTempered.MainDiagram
