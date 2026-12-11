import Langlands.BaseChange.Unitary.PrincipalSeriesRevTwist
import Langlands.BaseChange.Unitary.PrincipalSeriesSplitStep

/-!
# The `GL₂` of an adjacent pair of coordinates at a fixed factor

Let `w = w̄` be a fixed index of the similitude group, so that `B_w` is an unramified quadratic
extension with conjugation `c`, and let `p, q = p + 1` be adjacent coordinates with `q < q̄`,
where `ī` is the reversed coordinate. In the antidiagonal coordinates the unitary condition on
the `w`-component `X` is `X = J c(X)⁻ᵀ J⁻¹` (`fixedTwist_apply`), the twist `revTwist c` of
`GL_n(B_w)`. The four coordinates `p < q < q̄ < p̄` are distinct; for `A ∈ GL₂(B_w)` the matrix

`Ψ(A) = ι_{p,q}(A) · ι_{q̄,p̄}(revTwist c A)`

(blocks placed at `(p, q)` and at `(q̄, p̄)`) is fixed by the twist, and `A ↦ Ψ(A)` is a
homomorphism because the two blocks commute (`inertBlock`). The unitary element with
`w`-component `Ψ(A)` gives the homomorphism `Φ : GL₂(B_w) → G` (`inertEmbedding`). It maps
upper and lower unipotent, diagonal and integral matrices into `N`, the opposite radical, the
torus and the level `K`, and its coordinate `(p, q)` at `w` is the upper right entry of `A`.
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n)

private theorem ringCast_ringCast {a b d : D.W} (e₁ : a = b) (e₂ : b = d) (x : D.B a) :
    RingEquiv.cast (R := D.B) e₂ (RingEquiv.cast (R := D.B) e₁ x) =
      RingEquiv.cast (R := D.B) (e₁.trans e₂) x := by
  subst e₁ e₂
  rfl

private theorem ringCast_c {a b : D.W} (e : a = b) (z : D.B (D.bar a)) :
    RingEquiv.cast (R := D.B) e (D.c a z) =
      D.c b (RingEquiv.cast (R := D.B) (congrArg D.bar e) z) := by
  subst e
  rfl

/-- The conjugation of a fixed factor is an involution. -/
theorem fixedConj_fixedConj (w : D.W) (h : D.bar w = w) (x : D.B w) :
    D.fixedConj w h (D.fixedConj w h x) = x := by
  classical
  let y : ∀ v, D.B v := fun v => if e : w = v then RingEquiv.cast (R := D.B) e x else 0
  have key := D.c_involutive y w
  have hy : y w = x := by
    change (if e : w = w then RingEquiv.cast (R := D.B) e x else 0) = x
    simp only [↓reduceDIte]
    rfl
  have hyb : y (D.bar (D.bar w)) = RingEquiv.cast (R := D.B) (D.bar_involutive w).symm x := by
    change (if e : w = D.bar (D.bar w) then RingEquiv.cast (R := D.B) e x else 0) = _
    exact dite_eq_left_of_eq_true (eq_true (D.bar_involutive w).symm)
  rw [hy, hyb] at key
  change D.c w (RingEquiv.cast (R := D.B) h.symm
    (D.c w (RingEquiv.cast (R := D.B) h.symm x))) = x
  rw [D.ringCast_c h.symm, D.ringCast_ringCast]
  exact key

theorem fixedConj_continuous (w : D.W) (h : D.bar w = w) : Continuous (D.fixedConj w h) := by
  have key {v : D.W} (hv : v = w) (c : D.B v ≃+* D.B w) (hc : Continuous c) :
      Continuous ((RingEquiv.cast hv.symm).trans c) := by
    subst v
    exact hc
  exact key h (D.c w) (D.continuous_c w)

/-- The conjugation of a fixed factor preserves the valuation ring. -/
theorem fixedConj_mem_integer (w : D.W) (h : D.bar w = w) {x : D.B w}
    (hx : x ∈ (valuation (D.B w)).integer) :
    D.fixedConj w h x ∈ (valuation (D.B w)).integer := by
  have hsymm : ⇑(D.fixedConj w h).symm = ⇑(D.fixedConj w h) := funext fun y =>
    (D.fixedConj w h).symm_apply_eq.mpr (D.fixedConj_fixedConj w h y).symm
  have hc := D.fixedConj_continuous w h
  have hcs : Continuous (D.fixedConj w h).symm := by
    rw [hsymm]
    exact hc
  exact (LocalField.valuation_le_one_map_iff (D.fixedConj w h) hc hcs x).mpr hx

end UnramifiedUnitaryDatum

namespace SimilitudeModel

open GeneralLinear Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The antidiagonal form is the permutation matrix of the reversal of coordinates. -/
theorem form_eq_weylLong (w : C.unitary.W) : C.unitary.form w = weylLong n (C.unitary.B w) := by
  apply Units.ext
  ext i j
  change ((C.unitary.J w).val i j : C.unitary.B w) = weylLong n _ i j
  rw [C.standardForm w i j, weylLong_entry]
  have hij : (i.rev = j) ↔ (j.rev = i) :=
    ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩
  simp only [hij]

/-- At a fixed index the twist of the factor is the conjugate inverse transpose about the
antidiagonal. -/
theorem fixedTwist_apply (w : C.unitary.FixedIndex) (X : GL (Fin n) (C.unitary.B w)) :
    C.unitary.fixedTwist w X = revTwist (C.unitary.fixedConj w w.property) X := by
  change (MulAut.conj (C.unitary.form w) * _ * _ : MulAut (GL (Fin n) (C.unitary.B w))) X = _
  rw [C.form_eq_weylLong]
  rfl

/-- The coordinates `(p, q)`. -/
abbrev inertLeft {p q : Fin n} (hpq : q.val = p.val + 1) : Fin 2 ↪ Fin n :=
  pairEmbedding p q (ne_of_adjacent hpq)

/-- The mirrored coordinates `(q̄, p̄)`. -/
abbrev inertRight {p q : Fin n} (hpq : q.val = p.val + 1) : Fin 2 ↪ Fin n :=
  pairEmbedding q.rev p.rev (Fin.rev_injective.ne (ne_of_adjacent hpq)).symm

theorem inertRight_rev {p q : Fin n} (hpq : q.val = p.val + 1) (a : Fin 2) :
    inertRight hpq a.rev = (inertLeft hpq a).rev := by
  fin_cases a <;> rfl

theorem inertLeft_rev {p q : Fin n} (hpq : q.val = p.val + 1) (a : Fin 2) :
    inertLeft hpq a.rev = (inertRight hpq a).rev := by
  fin_cases a
  · exact (Fin.rev_rev q).symm
  · exact (Fin.rev_rev p).symm

theorem inert_disjoint {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) (a b : Fin 2) :
    inertLeft hpq a ≠ inertRight hpq b := by
  rw [Fin.lt_def, Fin.val_rev] at hq
  have h00 : p ≠ q.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have h01 : p ≠ p.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have h10 : q ≠ q.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have h11 : q ≠ p.rev := fun h => by rw [Fin.ext_iff, Fin.val_rev] at h; omega
  fin_cases a <;> fin_cases b
  exacts [h00, h01, h10, h11]

theorem inertRight_strictMono {p q : Fin n} (hpq : q.val = p.val + 1) :
    StrictMono (inertRight hpq) :=
  pairEmbedding_strictMono (Fin.rev_lt_rev.mpr (lt_of_adjacent hpq))

section Block

variable (w : C.unitary.FixedIndex) {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev)

/-- The block `Ψ(A) = ι_{p,q}(A) · ι_{q̄,p̄}(revTwist c A)` of `GL_n(B_w)`. -/
def inertBlock : GL (Fin 2) (C.unitary.B w) →* GL (Fin n) (C.unitary.B w) where
  toFun A := blockEmbed (inertLeft hpq) A *
    blockEmbed (inertRight hpq) (revTwist (C.unitary.fixedConj w w.property) A)
  map_one' := by simp
  map_mul' A B := by
    simp only [map_mul]
    exact (blockEmbed_commute (inert_disjoint hpq hq) _ _).mul_mul_mul_comm _ _

theorem inertBlock_apply (A : GL (Fin 2) (C.unitary.B w)) :
    C.inertBlock w hpq hq A = blockEmbed (inertLeft hpq) A *
      blockEmbed (inertRight hpq) (revTwist (C.unitary.fixedConj w w.property) A) := rfl

/-- `Ψ(A)` is fixed by the twist. -/
theorem revTwist_inertBlock (A : GL (Fin 2) (C.unitary.B w)) :
    revTwist (C.unitary.fixedConj w w.property) (C.inertBlock w hpq hq A) =
      C.inertBlock w hpq hq A := by
  rw [inertBlock_apply, map_mul, revTwist_blockEmbed _ (inertRight_rev hpq),
    revTwist_blockEmbed _ (inertLeft_rev hpq),
    revTwist_revTwist (C.unitary.fixedConj_fixedConj w w.property)]
  exact (blockEmbed_commute (inert_disjoint hpq hq) _ _).eq.symm

/-- The rows `p` and `q` of `Ψ(A)` are those of the block `A`. -/
theorem inertBlock_apply_left (A : GL (Fin 2) (C.unitary.B w)) (a : Fin 2) (j : Fin n) :
    (C.inertBlock w hpq hq A).val (inertLeft hpq a) j = (blockEmbed (inertLeft hpq) A).val
      (inertLeft hpq a) j := by
  rw [inertBlock_apply, blockEmbed_mul_blockEmbed_apply (inert_disjoint hpq hq)]
  simp

theorem inertBlock_mem_upperUnipotent {A : GL (Fin 2) (C.unitary.B w)}
    (hA : A ∈ upperUnipotent 2 (C.unitary.B w)) :
    C.inertBlock w hpq hq A ∈ upperUnipotent n (C.unitary.B w) := by
  have hA' := (mem_upperUnipotent_iff _ _ _).mp hA
  have hB := (mem_upperUnipotent_iff _ _ _).mp
    (revTwist_mem_upperUnipotent (C.unitary.fixedConj w w.property) hA)
  exact Subgroup.mul_mem _
    (blockEmbed_mem_upperUnipotent (pairEmbedding_strictMono (lt_of_adjacent hpq)) hA'.1 hA'.2)
    (blockEmbed_mem_upperUnipotent (inertRight_strictMono hpq) hB.1 hB.2)

theorem inertBlock_mem_lowerUnipotent {A : GL (Fin 2) (C.unitary.B w)}
    (hA : A ∈ lowerUnipotent 2 (C.unitary.B w)) :
    C.inertBlock w hpq hq A ∈ lowerUnipotent n (C.unitary.B w) := by
  have hA' := (mem_lowerUnipotent_iff _ _ _).mp hA
  have hB := (mem_lowerUnipotent_iff _ _ _).mp
    (revTwist_mem_lowerUnipotent (C.unitary.fixedConj w w.property) hA)
  exact Subgroup.mul_mem _
    (blockEmbed_mem_lowerUnipotent (pairEmbedding_strictMono (lt_of_adjacent hpq)) hA'.1 hA'.2)
    (blockEmbed_mem_lowerUnipotent (inertRight_strictMono hpq) hB.1 hB.2)

theorem inertBlock_isDiag {A : GL (Fin 2) (C.unitary.B w)} (hA : A.val.IsDiag) :
    (C.inertBlock w hpq hq A).val.IsDiag := by
  have h1 := blockEmbed_isDiag (inertLeft hpq) hA
  have h2 := blockEmbed_isDiag (inertRight hpq)
    (revTwist_isDiag (C.unitary.fixedConj w w.property) hA)
  intro i j hij
  rw [inertBlock_apply, blockEmbed_mul_blockEmbed_apply (inert_disjoint hpq hq)]
  split_ifs
  · exact h1 hij
  · exact h2 hij

theorem inertBlock_mem_integralMatrices {A : GL (Fin 2) (C.unitary.B w)}
    (hA : A ∈ integralMatrices (C.unitary.B w) 2) :
    C.inertBlock w hpq hq A ∈ integralMatrices (C.unitary.B w) n := by
  have hB := revTwist_mem_integralMatrices
    (fun x hx => C.unitary.fixedConj_mem_integer w w.property hx) hA
  rw [mem_integralMatrices_iff] at hA hB
  exact Subgroup.mul_mem _ (blockEmbed_mem_integralMatrices _ hA.1 hA.2)
    (blockEmbed_mem_integralMatrices _ hB.1 hB.2)

theorem continuous_inertBlock : Continuous (C.inertBlock w hpq hq) :=
  ((continuous_blockEmbed _).mul ((continuous_blockEmbed _).comp
    (continuous_revTwist (C.unitary.fixedConj_continuous w w.property))))

variable [LinearOrder C.unitary.W]

/-- The homomorphism `Φ : GL₂(B_w) → G` with `w`-component `Ψ(A)`. -/
def inertEmbedding : GL (Fin 2) (C.unitary.B w) →* C.G :=
  C.unitaryInclusion.comp (MonoidHom.codRestrict
    (MulEquiv.piUnits.symm.toMonoidHom.comp ((C.unitary.fixedPi w).comp (C.inertBlock w hpq hq)))
    C.unitary.G fun A => C.unitary.fixedPi_mem_G w
      ((C.fixedTwist_apply w _).trans (C.revTwist_inertBlock w hpq hq A)))

theorem toPi_inertEmbedding (A : GL (Fin 2) (C.unitary.B w)) (v : C.unitary.W) :
    C.toPi (C.inertEmbedding w hpq hq A) v = C.unitary.fixedPi w (C.inertBlock w hpq hq A) v := by
  rw [inertEmbedding, MonoidHom.comp_apply, toPi_unitaryInclusion]
  simp [UnramifiedUnitaryDatum.matrixComponent]

theorem toPi_inertEmbedding_self (A : GL (Fin 2) (C.unitary.B w)) :
    C.toPi (C.inertEmbedding w hpq hq A) w = C.inertBlock w hpq hq A := by
  rw [toPi_inertEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi]

theorem toPi_inertEmbedding_of_ne (A : GL (Fin 2) (C.unitary.B w)) {v : C.unitary.W}
    (hv : v ≠ w) : C.toPi (C.inertEmbedding w hpq hq A) v = 1 := by
  rw [toPi_inertEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi, Pi.mulSingle_eq_of_ne hv]

theorem twistPi_toPi_inertEmbedding (A : GL (Fin 2) (C.unitary.B w)) :
    C.twistPi (C.toPi (C.inertEmbedding w hpq hq A)) = C.toPi (C.inertEmbedding w hpq hq A) :=
  C.twistPi_toPi_of_multiplier_eq_one (C.multiplier_unitaryInclusion _)

theorem inertEmbedding_mem_N {A : GL (Fin 2) (C.unitary.B w)}
    (hA : A ∈ upperUnipotent 2 (C.unitary.B w)) : C.inertEmbedding w hpq hq A ∈ C.N := by
  refine C.mem_N_of_component (C.twistPi_toPi_inertEmbedding w hpq hq A) (w := w) ?_
    (fun v hv _ => C.toPi_inertEmbedding_of_ne w hpq hq A hv)
  rw [toPi_inertEmbedding_self]
  exact C.inertBlock_mem_upperUnipotent w hpq hq hA

theorem inertEmbedding_mem_oppositeRadical {A : GL (Fin 2) (C.unitary.B w)}
    (hA : A ∈ lowerUnipotent 2 (C.unitary.B w)) :
    C.inertEmbedding w hpq hq A ∈ C.oppositeRadical := by
  refine C.mem_oppositeRadical_of_component (C.twistPi_toPi_inertEmbedding w hpq hq A) (w := w)
    ?_ (fun v hv _ => C.toPi_inertEmbedding_of_ne w hpq hq A hv)
  rw [toPi_inertEmbedding_self]
  exact C.inertBlock_mem_lowerUnipotent w hpq hq hA

theorem inertEmbedding_mem_T {A : GL (Fin 2) (C.unitary.B w)} (hA : A.val.IsDiag) :
    C.inertEmbedding w hpq hq A ∈ C.T := by
  refine C.mem_T_of_component (C.twistPi_toPi_inertEmbedding w hpq hq A) (w := w) ?_
    (fun v hv _ => C.toPi_inertEmbedding_of_ne w hpq hq A hv)
  rw [toPi_inertEmbedding_self]
  exact C.inertBlock_isDiag w hpq hq hA

theorem inertEmbedding_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n]
    {A : GL (Fin 2) (C.unitary.B w)} (hA : A ∈ integralMatrices (C.unitary.B w) 2) :
    C.inertEmbedding w hpq hq A ∈ C.K.subgroup := by
  refine C.mem_K_of_component (C.twistPi_toPi_inertEmbedding w hpq hq A) (w := w) ?_
    (fun v hv _ => C.toPi_inertEmbedding_of_ne w hpq hq A hv)
  rw [toPi_inertEmbedding_self]
  exact C.inertBlock_mem_integralMatrices w hpq hq hA

/-- The coordinate `(p, q)` at `w` of `Φ(A)` is the upper right entry of `A`. -/
theorem inertCoordinate_inertEmbedding (A : GL (Fin 2) (C.unitary.B w)) :
    (C.toPi (C.inertEmbedding w hpq hq A) w).val p q = A.val 0 1 := by
  rw [toPi_inertEmbedding_self]
  exact (C.inertBlock_apply_left w hpq hq A 0 q).trans
    (blockEmbed_apply_range (inertLeft hpq) A 0 1)

/-- `Φ` is continuous. -/
theorem continuous_inertEmbedding [IsTopologicalRing S] [T2Space S] [NeZero n] :
    Continuous (C.inertEmbedding w hpq hq) := by
  refine C.continuous_of_twistPi (C.twistPi_toPi_inertEmbedding w hpq hq) fun v => Or.inl ?_
  by_cases h1 : v = w
  · subst h1
    exact (C.continuous_inertBlock w hpq hq).congr fun A =>
      (C.toPi_inertEmbedding_self w hpq hq A).symm
  · have hc : Continuous fun _ : GL (Fin 2) (C.unitary.B w) =>
        (1 : GeneralLinear n (C.unitary.B v)) := continuous_const
    exact hc.congr fun A => (C.toPi_inertEmbedding_of_ne w hpq hq A h1).symm

end Block

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
