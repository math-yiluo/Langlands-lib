import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.Shimura.Unitary.AntidiagonalIwasawa
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Group.GL.CartanProof
import Langlands.Representation.Aubert.General.RationalIwasawaCartan

/-!
# Iwasawa decomposition of the similitude group

Every element `g` of the similitude group of `SimilitudeModel` can be written `g = b k` with
`b` in the upper triangular Borel subgroup `C.B` and `k` in the hyperspecial level `C.K`
(`SimilitudeModel.exists_mul_mem_B`). The decomposition is made one component at a time.
At a component `w` fixed by the involution of the index set, the component of `g` is a
similitude for the antidiagonal Hermitian form over the field `B_w` with its involution,
and `AntidiagonalIwasawa.antidiagonalIwasawa` provides an integral isometry making it upper
triangular. At a component `w` with `w̄ ≠ w`, the Iwasawa decomposition of `GL_n(B_w)`
provides an integral matrix making the component upper triangular, and it is completed to
an element of `C.K` by its inverse adjoint at `w̄`. The similitude equation then makes the
component at `w̄` upper triangular as well. Since `C.K` is compact, the quotient
`C.B \ C.G` is compact.
-/

noncomputable section

open Matrix

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open Langlands.GeneralLinear Langlands.Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The adjoint of a matrix tuple is the identity at every component whose conjugate
component is the identity. -/
theorem adjoint_apply_eq_one {A : C.unitary.R} {z : C.unitary.W}
    (h : A (C.unitary.bar z) = 1) : C.adjoint A z = 1 := by
  ext i j
  rw [C.adjoint_entry, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : j.rev ≠ i.rev := fun e => hij (Fin.rev_inj.mp e).symm
    simp only [hne, hij, ite_false, map_zero]

theorem adjoint_mem_order {A : C.unitary.R} (hA : A ∈ C.unitary.order) :
    C.adjoint A ∈ C.unitary.order :=
  C.unitary.involution_mem_order hA

/-- An integral isometry of the matrix tuple comes from an element of the hyperspecial
level with multiplier one. -/
theorem exists_mem_K_of_isometry [IsTopologicalRing S] [T2Space S] [NeZero n]
    {X : C.unitary.R} (hX : X ∈ C.unitary.order)
    (h : X * C.adjoint X = 1) :
    ∃ k ∈ C.K.subgroup, ((C.matrixUnit k : C.H) : C.unitary.R) = X := by
  have h' : C.adjoint X * X = 1 := funext fun w => mul_eq_one_comm.mp (congrFun h w)
  let u : C.H := ⟨X, C.adjoint X, h, h'⟩
  have hu : (u, (1 : Sˣ)) ∈ C.adjoint.similitudes := by
    rw [AlgebraInvolution.mem_similitudes_iff]
    change X * C.adjoint X = algebraMap S C.unitary.R 1
    rw [h, map_one]
  refine ⟨⟨(u, 1), hu⟩, ?_, rfl⟩
  change u ∈ C.unitary.KH.subgroup
  exact ⟨hX, C.adjoint_mem_order hX⟩

/-- The upper triangular condition on the `w`-component of an element. -/
abbrev IsUpperAt (g : C.G) (w : C.unitary.W) : Prop :=
  C.toPi g w ∈ upperTriangularSubgroup n (C.unitary.B w)

theorem isUpperAt_mul_of_eq_one {g k : C.G} {w : C.unitary.W} (hg : C.IsUpperAt g w)
    (hk : (C.matrixUnit k : C.unitary.R) w = 1) : C.IsUpperAt (g * k) w := by
  have hk' : C.toPi k w = 1 := Units.ext hk
  change C.toPi (g * k) w ∈ _
  rw [map_mul, Pi.mul_apply, hk', mul_one]
  exact hg

/-- The similitude equation makes the component at `w̄` upper triangular when the component
at `w` is. -/
theorem isUpperAt_bar [IsTopologicalRing S] [T2Space S] [NeZero n] {g : C.G}
    {w : C.unitary.W} (hg : C.IsUpperAt g w) : C.IsUpperAt g (C.unitary.bar w) := by
  set z := C.unitary.bar w
  have hg' : C.IsUpperAt g (C.unitary.bar z) := (C.unitary.bar_involutive w).symm ▸ hg
  have hτ : C.twistPi (C.toPi g) z ∈ upperTriangularSubgroup n (C.unitary.B z) := by
    have hinv := inv_mem hg'
    rw [mem_upperTriangularSubgroup_iff] at hinv ⊢
    intro i j hji
    change (C.twistPi (C.toPi g) z).val i j = 0
    rw [twistPi_entry]
    have := hinv j.rev i.rev (Fin.rev_lt_rev.mpr hji)
    change ((C.toPi g (C.unitary.bar z))⁻¹).val j.rev i.rev = 0 at this
    rw [this, map_zero]
  let s : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g))
  have hs : s z ∈ upperTriangularSubgroup n (C.unitary.B z) := by
    rw [mem_upperTriangularSubgroup_iff]
    intro i j hji
    change (algebraMap S C.unitary.R (C.multiplier g : S)) z i j = 0
    change C.scalarMatrix (C.multiplier g : S) z i j = 0
    rw [C.scalarMatrix_apply]
    simp only [ne_of_gt hji, ite_false]
  have he : C.toPi g = s * C.twistPi (C.toPi g) := by
    rw [C.twistPi_toPi, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      one_mul]
  change C.toPi g z ∈ _
  rw [he, Pi.mul_apply]
  exact mul_mem hs hτ

/-- At a component fixed by the involution of the index set, an element of the hyperspecial
level that is the identity at the other components makes the component upper
triangular. -/
theorem exists_upper_fixed [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G)
    (w : C.unitary.W) (hw : C.unitary.bar w = w) :
    ∃ k ∈ C.K.subgroup, C.IsUpperAt (g * k) w ∧
      ∀ z, z ≠ w → (C.matrixUnit k : C.unitary.R) z = 1 := by
  classical
  let c' := C.unitary.fixedConj w hw
  have hcast (A : C.unitary.R) (a b : Fin n) :
      C.unitary.c w (A (C.unitary.bar w) a b) = c' (A w a b) := by
    have key : ∀ (v : C.unitary.W) (hv : v = w),
        (RingEquiv.cast hv.symm : C.unitary.B w ≃+* C.unitary.B v) (A w a b) = A v a b := by
      intro v hv
      subst hv
      rfl
    change _ = C.unitary.c w ((RingEquiv.cast hw.symm) (A w a b))
    rw [key _ hw]
  have hadj (A : C.unitary.R) :
      C.adjoint A w = AntidiagonalCartan.adjoint Fin.revPerm c'.toRingHom (A w) := by
    ext i j
    rw [C.adjoint_entry, hcast, AntidiagonalCartan.adjoint_apply]
    rfl
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let single (x : C.unitary.B w) : C.unitary.R := Pi.single w (Matrix.of fun _ _ => x)
  have hsingle (x : C.unitary.B w) : C.adjoint (single x) w i0 i0 = c' x := by
    rw [hadj, AntidiagonalCartan.adjoint_apply]
    simp [single]
  have hc (x : C.unitary.B w) : c'.toRingHom (c'.toRingHom x) = x := by
    have h1 := congrArg (fun A : C.unitary.R => A w i0 i0)
      (C.adjoint.apply_apply (single x))
    rw [hadj, AntidiagonalCartan.adjoint_apply, hadj, AntidiagonalCartan.adjoint_apply] at h1
    simpa [single] using h1
  have hv (x : C.unitary.B w) (hx : ValuativeRel.valuation (C.unitary.B w) x ≤ 1) :
      ValuativeRel.valuation (C.unitary.B w) (c'.toRingHom x) ≤ 1 := by
    have hmem : single x ∈ C.unitary.order := by
      intro z i j
      by_cases hz : z = w
      · subst hz
        simp only [single, Pi.single_eq_same, Matrix.of_apply]
        exact hx
      · simp only [single, Pi.single_eq_of_ne hz, Matrix.zero_apply]
        exact zero_mem _
    have := C.adjoint_mem_order hmem w i0 i0
    rw [hsingle] at this
    exact this
  let X : Matrix (Fin n) (Fin n) (C.unitary.B w) := (C.matrixUnit g : C.unitary.R) w
  let μ : C.unitary.B w := C.scalar (C.multiplier g : S) w
  have hμ : μ ≠ 0 := by
    have hu : IsUnit (C.scalar (C.multiplier g : S)) := (C.multiplier g).isUnit.map C.scalar
    exact (Pi.isUnit_iff.mp hu w).ne_zero
  have hX : X * AntidiagonalCartan.adjoint Fin.revPerm c'.toRingHom X = μ • 1 := by
    have hsim := (AlgebraInvolution.mem_similitudes_iff C.adjoint g.val).mp g.property
    have hw' := congrFun hsim w
    rw [Pi.mul_apply, hadj] at hw'
    have hw'' : X * AntidiagonalCartan.adjoint Fin.revPerm c'.toRingHom X =
        (algebraMap S C.unitary.R (C.multiplier g : S)) w := hw'
    rw [hw'']
    ext i j
    change C.scalarMatrix (C.multiplier g : S) w i j = _
    rw [C.scalarMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [μ]
  obtain ⟨V, hV, hup⟩ := AntidiagonalIwasawa.antidiagonalIwasawa
    (v := ValuativeRel.valuation (C.unitary.B w)) (c := c'.toRingHom) hc hv X hμ hX
  let Y : C.unitary.R := Function.update 1 w V
  have hYw : Y w = V := Function.update_self _ _ _
  have hYz (z : C.unitary.W) (hz : z ≠ w) : Y z = 1 := by
    simp only [Y, Function.update_of_ne hz, Pi.one_apply]
  have hYo : Y ∈ C.unitary.order := by
    intro z i j
    by_cases hz : z = w
    · subst hz
      rw [hYw]
      exact hV.1 i j
    · rw [hYz z hz]
      exact (C.unitary.order.one_mem : (1 : C.unitary.R) ∈ C.unitary.order) z i j
  have hYi : Y * C.adjoint Y = 1 := by
    funext z
    rw [Pi.mul_apply, Pi.one_apply]
    by_cases hz : z = w
    · subst hz
      rw [hadj, hYw]
      exact hV.2
    · have hbz : C.unitary.bar z ≠ w := by
        intro he
        apply hz
        calc z = C.unitary.bar (C.unitary.bar z) := (C.unitary.bar_involutive z).symm
          _ = C.unitary.bar w := by rw [he]
          _ = w := hw
      rw [hYz z hz, C.adjoint_apply_eq_one (hYz _ hbz), one_mul]
  obtain ⟨k, hk, hkY⟩ := C.exists_mem_K_of_isometry hYo hYi
  refine ⟨k, hk, ?_, fun z hz => by rw [hkY, hYz z hz]⟩
  show C.toPi (g * k) w ∈ upperTriangularSubgroup n (C.unitary.B w)
  rw [mem_upperTriangularSubgroup_iff]
  intro i j hji
  change ((C.matrixUnit g : C.unitary.R) * (C.matrixUnit k : C.unitary.R)) w i j = 0
  rw [hkY, Pi.mul_apply, hYw]
  exact hup hji

/-- At a component `w` with `w̄ ≠ w`, an element of the hyperspecial level that is the
identity away from `w` and `w̄` makes the component at `w` upper triangular. -/
theorem exists_upper_split [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G)
    (w : C.unitary.W) (hw : C.unitary.bar w ≠ w) :
    ∃ k ∈ C.K.subgroup, C.IsUpperAt (g * k) w ∧
      ∀ z, z ≠ w → z ≠ C.unitary.bar w → (C.matrixUnit k : C.unitary.R) z = 1 := by
  classical
  obtain ⟨k0, hk0, hup⟩ := Langlands.GeneralLinear.Iwasawa.exists_mul_upperTriangular
    (ValuativeRel.valuation (C.unitary.B w)) n (C.toPi g w)
  let Y : C.unitary.R := Function.update 1 w k0.val
  let Yi : C.unitary.R := Function.update 1 w (k0⁻¹).val
  have hYw : Y w = k0.val := Function.update_self _ _ _
  have hYiw : Yi w = (k0⁻¹).val := Function.update_self _ _ _
  have hYz (z : C.unitary.W) (hz : z ≠ w) : Y z = 1 := by
    simp only [Y, Function.update_of_ne hz, Pi.one_apply]
  have hYiz (z : C.unitary.W) (hz : z ≠ w) : Yi z = 1 := by
    simp only [Yi, Function.update_of_ne hz, Pi.one_apply]
  have hθ : C.adjoint Yi w = 1 := C.adjoint_apply_eq_one (hYiz _ hw)
  have hXY : Y * Yi = 1 := by
    funext z
    rw [Pi.mul_apply, Pi.one_apply]
    by_cases hz : z = w
    · subst hz
      rw [hYw, hYiw]
      exact k0.mul_inv
    · rw [hYz z hz, hYiz z hz, mul_one]
  have hcomm : Commute (C.adjoint Yi) Yi := by
    change C.adjoint Yi * Yi = Yi * C.adjoint Yi
    funext z
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hz : z = w
    · subst hz
      rw [hθ, one_mul, mul_one]
    · rw [hYiz z hz, one_mul, mul_one]
  let Z := Y * C.adjoint Yi
  have hZ : Z * C.adjoint Z = 1 := by
    calc Z * C.adjoint Z = (Y * Yi) * (C.adjoint Yi * C.adjoint Y) := by
          simp only [Z, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_apply]
          exact hcomm.mul_mul_mul_comm Y (C.adjoint Y)
      _ = 1 := by
          rw [← AlgebraInvolution.apply_mul, hXY, AlgebraInvolution.apply_one, mul_one]
  have hone : (1 : C.unitary.R) ∈ C.unitary.order := C.unitary.order.one_mem
  have hint : Z ∈ C.unitary.order := by
    have hY : Y ∈ C.unitary.order := by
      intro z i j
      by_cases hz : z = w
      · subst hz
        rw [hYw]
        exact Cartan.entry_mem_of_mem hk0 i j
      · rw [hYz z hz]
        exact hone z i j
    have hYi' : Yi ∈ C.unitary.order := by
      intro z i j
      by_cases hz : z = w
      · subst hz
        rw [hYiw]
        exact Cartan.entry_mem_of_mem (inv_mem hk0) i j
      · rw [hYiz z hz]
        exact hone z i j
    exact mul_mem hY (C.adjoint_mem_order hYi')
  obtain ⟨k, hk, hkZ⟩ := C.exists_mem_K_of_isometry hint hZ
  refine ⟨k, hk, ?_, fun z hz hzb => ?_⟩
  · show C.toPi (g * k) w ∈ upperTriangularSubgroup n (C.unitary.B w)
    rw [mem_upperTriangularSubgroup_iff]
    intro i j hji
    change ((C.matrixUnit g : C.unitary.R) * (C.matrixUnit k : C.unitary.R)) w i j = 0
    rw [hkZ]
    simp only [Z, Pi.mul_apply, hθ, mul_one, hYw]
    exact hup hji
  · have hbz : C.unitary.bar z ≠ w := by
      intro he
      apply hzb
      rw [← he, C.unitary.bar_involutive z]
    have hzθ : C.adjoint Yi z = 1 := C.adjoint_apply_eq_one (hYiz _ hbz)
    rw [hkZ]
    simp only [Z, Pi.mul_apply, hzθ, mul_one, hYz z hz]

/-- **Iwasawa decomposition** of the similitude group: every element becomes an element of
the upper triangular Borel subgroup after right multiplication by an element of the
hyperspecial level. -/
theorem exists_mul_mem_B [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G) :
    ∃ k ∈ C.K.subgroup, g * k ∈ C.B := by
  classical
  have : Fintype C.unitary.W := Fintype.ofFinite _
  suffices h : ∀ s : Finset C.unitary.W,
      ∃ k ∈ C.K.subgroup, ∀ w ∈ s, C.IsUpperAt (g * k) w by
    obtain ⟨k, hk, hall⟩ := h Finset.univ
    refine ⟨k, hk, ?_⟩
    rw [C.mem_B_iff_toPi]
    exact (Subgroup.mem_pi _).mpr fun w _ => hall w (Finset.mem_univ w)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  | insert w s hws ih =>
    obtain ⟨k, hk, hs⟩ := ih
    obtain ⟨b, hb, hup, hrest⟩ : ∃ b ∈ C.K.subgroup, C.IsUpperAt (g * k * b) w ∧
        ∀ z, z ≠ w → z ≠ C.unitary.bar w → (C.matrixUnit b : C.unitary.R) z = 1 := by
      by_cases hw : C.unitary.bar w = w
      · obtain ⟨b, hb, hup, hrest⟩ := C.exists_upper_fixed (g * k) w hw
        exact ⟨b, hb, hup, fun z hz _ => hrest z hz⟩
      · exact C.exists_upper_split (g * k) w hw
    refine ⟨k * b, mul_mem hk hb, fun z hz => ?_⟩
    rw [← mul_assoc]
    by_cases hzw : z = w
    · rw [hzw]
      exact hup
    by_cases hzb : z = C.unitary.bar w
    · rw [hzb]
      exact C.isUpperAt_bar hup
    exact C.isUpperAt_mul_of_eq_one (hs z ((Finset.mem_insert.mp hz).resolve_left hzw))
      (hrest z hzw hzb)

/-- The similitude group is the product of its upper triangular Borel subgroup and the
compact hyperspecial level. -/
theorem hasCompactCosetCover_B [IsTopologicalRing S] [T2Space S] [NeZero n] :
    Induction.HasCompactCosetCover C.B := by
  refine ⟨C.K.subgroup, C.K.isCompact, fun g => ?_⟩
  obtain ⟨k, hk, hgk⟩ := C.exists_mul_mem_B g
  exact ⟨g * k, hgk, k⁻¹, inv_mem hk, by rw [mul_inv_cancel_right]⟩

/-- The quotient of the similitude group by the upper triangular Borel subgroup is
compact. -/
theorem compactSpace_leftQuotient_B [IsTopologicalRing S] [T2Space S] [NeZero n] :
    CompactSpace (Induction.LeftQuotient C.principalSeriesBorel.borel.P) :=
  Induction.compactSpace_of_hasCompactCosetCover C.hasCompactCosetCover_B

end Langlands.BaseChange.Unitary.SimilitudeModel
