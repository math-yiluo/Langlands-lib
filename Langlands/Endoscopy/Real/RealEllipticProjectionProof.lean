import Langlands.Endoscopy.Real.RealEllipticProjectionStatement
import Langlands.Endoscopy.Real.RealEllipticComponentProof

/-! # The connected elliptic torus lift in the two odd dual groups -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil EllipticInvolution EllipticComponent
  EllipticBlockWeil EllipticCross

namespace EllipticProjection

variable {m : ℕ} {I : Type} [Fintype I]

/-- The reciprocal diagonal action belongs to the determinant-one bilinear isometry group. -/
private theorem exists_diagonal (s : ℤˣ) (a : I → ℂˣ) :
    ∃ g : Proper I s, ∀ x, g.val x = diagonalAction a x := by
  have hs : ((s : ℤ) : ℂ) ≠ 0 := by exact_mod_cast s.ne_zero
  have h := Set.ext_iff.mp (realEllipticComponent I _ hs) (diagonalAction a)
  obtain ⟨⟨⟨g, hd⟩, hg⟩, _⟩ := h.mpr ⟨a, rfl⟩
  refine ⟨⟨g.toLinearEquiv, (preserves_iff _ _).mpr g.map_app, ?_⟩, congrFun hg⟩
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact hd

/-- Restrict the ordinary multipliers to the coordinates of one block. -/
private theorem diagonal_hom (j : I → Fin m) (s : ℤˣ) :
    ∃ D : EllipticDual m →* Proper I s,
      ∀ t x, (D t).val x = diagonalAction (fun i => t (some (j i))) x := by
  choose g hg using fun t : EllipticDual m => exists_diagonal s (fun i => t (some (j i)))
  refine ⟨MonoidHom.mk' g ?_, hg⟩
  intro a b
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change (g (a * b)).val x = (g a).val ((g b).val x)
  rw [hg, hg, hg]
  refine Prod.ext (funext fun i => ?_) rfl
  simp [diagonalAction, pairScale, mul_assoc, mul_left_comm]

/-- The swap on the odd Weil coset inverts each reciprocal multiplier. -/
private theorem intertwine (j : I → Fin m) (k : I → ℕ) (s : ℤˣ)
    (w : RealWeil) (t : EllipticDual m) (x : OddSpace I) :
    diagonalAction (fun i => ellipticAction m w t (some (j i))) ((parameter k s w).val x) =
      (parameter k s w).val (diagonalAction (fun i => t (some (j i))) x) := by
  let c := letter (orientation I s) w
  change diagonalAction _ (c • block k s w x) = c • block k s w (diagonalAction _ x)
  rw [block_apply, block_apply, ellipticAction_apply]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [diagonalAction, Prod.smul_fst, Pi.smul_apply, plane_formula]
  cases w.parity <;> simp [pairScale, mul_left_comm]

/-- Extend the diagonal map by the normalized Weil parameter and restrict to the torus. -/
private theorem block_lift (j : I → Fin m) (k : I → ℕ) (s : ℤˣ) :
    ∃ B : torus m →* Proper I s, ∀ x u, (B x).val u =
      diagonalAction (fun i => x.val.left (some (j i))) ((parameter k s x.val.right).val u) := by
  obtain ⟨D, hD⟩ := diagonal_hom j s
  have he (w : RealWeil) : D.comp (ellipticAction m w).toMonoidHom =
      (MulAut.conj (parameter k s w)).toMonoidHom.comp D := by
    apply MonoidHom.ext
    intro t
    change D (ellipticAction m w t) = parameter k s w * D t * (parameter k s w)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro u
    change (D (ellipticAction m w t)).val ((parameter k s w).val u) =
      (parameter k s w).val ((D t).val u)
    rw [hD, hD, intertwine]
  exact ⟨(SemidirectProduct.lift D (parameter k s) he).comp (torus m).subtype,
    fun x u => hD x.val.left ((parameter k s x.val.right).val u)⟩

/-- With trivial Weil component the first coordinate of each pair detects its multiplier. -/
private theorem kernel_coordinates {j : I → Fin m} {k : I → ℕ} {s : ℤˣ}
    {B : torus m →* Proper I s}
    (hB : ∀ x u, (B x).val u =
      diagonalAction (fun i => x.val.left (some (j i))) ((parameter k s x.val.right).val u))
    {x : torus m} (hw : x.val.right = 1) (h : B x = 1) (i : I) :
    x.val.left (some (j i)) = 1 := by
  let v : OddSpace I := (fun _ => (1, 0), 0)
  have he := hB x v
  rw [hw, map_one, h] at he
  change v = diagonalAction (fun a => x.val.left (some (j a))) v at he
  apply Units.ext
  simpa [v, diagonalAction, pairScale] using congrArg (fun u => (u.1 i).1) he.symm

end EllipticProjection

open EllipticProjection

/-- The two normalized sign blocks and the Weil projection give a faithful torus lift. -/
theorem realEllipticProjection : RealEllipticProjectionStatement := by
  intro m r
  obtain ⟨P, hP⟩ := block_lift (fun i : Pos r => i.val)
    (fun i => rho r (some i.val)) (r none)
  obtain ⟨N, hN⟩ := block_lift (fun i : NegIdx r => i.val)
    (fun i => rho r (some i.val)) (-r none)
  let p : torus m →* RealWeil := SemidirectProduct.rightHom.comp (torus m).subtype
  let ι : ConnectedLift r := (P.prod N).prod p
  refine ⟨ι, ?_, fun _ => rfl, hP, hN⟩
  apply (injective_iff_map_eq_one ι).mpr
  intro x hx
  have hw : x.val.right = 1 := congrArg Prod.snd hx
  have hp : P x = 1 := congrArg (fun y => y.1.1) hx
  have hn : N x = 1 := congrArg (fun y => y.1.2) hx
  refine Subtype.ext (SemidirectProduct.ext ?_ hw)
  funext i
  cases i with
  | none => exact x.property
  | some i =>
    by_cases hi : r (some i) = 1
    · exact kernel_coordinates hP hw hp ⟨i, hi⟩
    · exact kernel_coordinates hN hw hn ⟨i, hi⟩

end Langlands.Endoscopy.Real
