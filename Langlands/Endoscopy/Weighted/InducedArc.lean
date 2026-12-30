import Langlands.Endoscopy.Weighted.ShiftArc
import Langlands.Endoscopy.Weighted.LeviIntegralDual
import Langlands.Endoscopy.Weighted.ProjectedComparison

/-! # Recovering the induced unit distributions along a common sequence -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial nonZeroDivisors
namespace Langlands.Endoscopy.Weighted

namespace LogGerm

/-- Small root coordinates give a single cocharacter with equal valuations
of all root exponents. The coordinate family need not be a lattice basis. -/
theorem SmallRootCoordinates.exists_logLine {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    (h : SmallRootCoordinates S) {p : ℕ} [Fact p.Prime] (hp : 5 < p) (hc : S.card < p) :
    Nonempty (LogLine p S) := by
  classical
  obtain ⟨r, Δ, hΔ, hS⟩ := h
  choose c hn hb he using fun α : ↥S => hS α.val α.property
  let f (α : ↥S) : (Fin r → ℤ) →+ ZMod p :=
    { toFun := fun x => ((∑ j, c α j * x j : ℤ) : ZMod p)
      map_zero' := by simp
      map_add' := by intro x y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_add] }
  have hf (α : ↥S) : ∃ x, f α x ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hn α)
    have hn6 : p ≠ 6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ Fact.out : Nat.Prime 6)
    have hlt : (c α j).natAbs < p := (hb α j).trans_lt (by omega)
    refine ⟨Pi.single j 1, ?_⟩
    change ((∑ k, c α k * (Pi.single j 1 : Fin r → ℤ) k : ℤ) : ZMod p) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    simpa [Pi.single_apply] using Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hj) hlt
  obtain ⟨u, hu⟩ := LeviRootCoordinates.exists_avoid_kernels f hf Finset.univ (by simpa using hc)
  obtain ⟨g, hg⟩ := ((Module.Basis.span hΔ).constr ℚ fun j => (u j : ℚ)).exists_extend
  have hgΔ (j : Fin r) : g (fun i => (Δ j i : ℚ)) = u j := by
    have hj := DFunLike.congr_fun hg ((Module.Basis.span hΔ) j)
    rw [Module.Basis.constr_basis, Module.Basis.span_apply] at hj
    exact hj
  let e := Pi.basisFun ℚ I
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ (fun i => g (e i))
  choose w hw using hd
  refine ⟨w, d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  intro α hα
  let a : ↥S := ⟨α, hα⟩
  refine ⟨∑ j, c a j * u j, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hu a (Finset.mem_univ _)
  let x : I → ℚ := fun i => α i
  have hx : x = ∑ j, (c a j : ℚ) • (fun i => (Δ j i : ℚ)) := by
    funext i
    have hi : α i = ∑ j, c a j * Δ j i := he a i
    simp [x, hi, Finset.sum_apply]
  have hxe : ∑ i, (α i : ℚ) • e i = x := by
    simpa only [e, Pi.basisFun_repr, x] using e.sum_repr x
  have hsum : ∑ i, (α i : ℚ) * g (e i) = ((∑ j, c a j * u j : ℤ) : ℚ) := by
    simpa [hgΔ] using congrArg g (hxe.trans hx)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_mul, ← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (w i : ℚ) = (d.val : ℚ) * g (e i) := by
    simpa only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] using hw i
  rw [Int.cast_mul, hi, mul_left_comm]

end LogGerm

universe t v w e l s k b
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open LogGerm OrbitalGerm Langlands.Endoscopy.SimultaneousTransfer

namespace LogGerm.ShiftArc
variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {V : Type b} [AddCommGroup V] [Module ℂ V]
  (T : ShiftArc F S) (f : Torus F I → Module.Dual ℂ V) (c : Module.Dual ℂ V)

/-- A polynomial-valued linear map represents the shifts asymptotically on
this sequence and specializes at zero to the original form. -/
def Recovers (p : V →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ δ, (p δ).eval 0 = c δ ∧ T.Approximates (fun a => f a δ) (p δ)

/-- Uniqueness of the asymptotic polynomial gives linear dependence on the
input, without any linearity hypothesis on the chosen germ representatives. -/
theorem exists_recovers [CharZero F]
    (h : ∀ δ, Expansion S coordinateRadius (fun a => f a δ) (c δ)) :
    ∃ p, T.Recovers f c p := by
  choose p hp ha using fun δ => T.expansion (h δ)
  refine ⟨⟨⟨p, ?_⟩, ?_⟩, fun δ => ⟨hp δ, ha δ⟩⟩
  · intro x y
    apply T.unique (ha (x + y)) (g := fun a => f a (x + y)) _ (Eventually.of_forall fun _ => rfl)
    have hsum := Tendsto.add (ha x) (ha y)
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    simp only [map_add, Polynomial.eval_add]
    ring
  · intro z x
    change p (z • x) = z • p x
    apply T.unique (ha (z • x)) (g := fun a => f a (z • x)) _ (Eventually.of_forall fun _ => rfl)
    have hsmul := (ha x).const_smul z
    rw [smul_zero] at hsmul
    refine hsmul.congr' (Eventually.of_forall fun n => ?_)
    simp only [map_smul, Polynomial.eval_smul, smul_sub]

end LogGerm.ShiftArc

namespace Unramified.InducedShifts
variable {P : InducedRegular.{t,v,w,t,e,l} F} {H : InducedClasses.{t,v,w,t,e,l,s,k} P}
  (U : InducedShifts H)

/-- Shift on the endoscopic side after applying the torus map. -/
def shiftedEndoscopic (a : Torus F U.I) : Module.Dual ℂ (geometric P.B (classFilter H.q)) :=
  ((distributionTower P.tower P.aux).rE P.root P.D.coefficient).comp
    ((U.b (torusMap U.D a)).onDist.comp (geometric P.B (classFilter H.q)).subtype)

/-- Apply the ordinary shift after transposing transfer. -/
def shiftedTransferred (a : Torus F U.I) : Module.Dual ℂ (geometric P.B (classFilter H.q)) :=
  P.R.r.comp ((U.a a).onDist.comp
    (P.L.T.dualMap.comp (geometric P.B (classFilter H.q)).subtype))

variable [CharZero F]

theorem exists_shiftArc (hp : 5 < residueChar F) : Nonempty (ShiftArc F U.S) := by
  classical
  let _ : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  have hcard : U.S.card < residueChar F := by
    rw [U.restricted.source]
    apply lt_of_le_of_lt _ (lt_trans (Nat.lt_succ_self _) P.bound.dim_add_one_lt)
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans (by simpa using U.card))
  obtain ⟨L⟩ := (U.roots hp).1.exists_logLine hp hcard
  exact L.exists_shiftArc hp

/-- The expansions on the geometric subspace need only the central shift
data, with no comparison of values on the regular locus. -/
theorem unitExpansions (hp : 5 < residueChar F) (δ : geometric P.B (classFilter H.q)) :
    Expansion U.S coordinateRadius (fun a => U.shiftedEndoscopic a δ) (H.endoscopicUnit δ) ∧
    Expansion U.S coordinateRadius (fun a => U.shiftedTransferred a δ) (H.transferredUnit δ) := by
  obtain ⟨ho, hst⟩ := weightedShift.{t,v,w,t}
  obtain ⟨-, -, hd, hd', -, -, hpull⟩ := twistPullback.{t} F U.I U.J U.S U.S' U.D (U.roots hp).2
  constructor
  · have h := (hst F U.J U.S' coordinateRadius hd' P.B (distributionTower P.tower P.aux)
      (fun a => (U.b a).onDist) δ.val (U.auxiliary δ.val ((H.mem_stable_iff δ.val).mp δ.prop))).2.2
        P.D.inducedElliptic P.root P.D.coefficient
    exact (hpull _ _ h).1
  · have hmem := (orbitalSupport.{t,v,s}.2.2 P.A H.Y H.p H.ordinary _).mp
      (H.geometricTransfer δ).prop
    exact (ho F U.I U.S coordinateRadius hd P.A P.R U.W (fun a => (U.a a).onDist)
      U.ordinary).2 _ (U.covers _ hmem)

/-- The regular comparison gives equality in general position before taking
constant terms. The neighborhood can depend on the distribution. -/
theorem generic_eq (hp : 5 < residueChar F) (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : geometric P.B (classFilter H.q)) :
    GenericEq U.S (fun a => U.shiftedEndoscopic a δ) (fun a => U.shiftedTransferred a δ) := by
  obtain ⟨h, hv, -⟩ := inducedRegular.{t,v,w,t,0,e,l}.2.2 F Unit (fun _ => P)
  let Q := P.toRegular (h ())
  have hreg : ∀ j : Q.h.regular, Q.endoscopic (Q.B.eval j.val) = Q.transferred (Q.B.eval j.val) :=
    fun j => (hv () j).1.trans ((hr j).trans (hv () j).2.symm)
  have m := H.matchedInvariants
  have hE := H.localExpansions (h ()) m hg
  let C := H.toClassData (h ()) m
  let A := U.toClassShifts hp (h ()) m
  obtain ⟨hR, hS⟩ := semisimpleExtension.{t,v,w,t,0,s,k}.1 F Q C A
  let L := C.germSupports hE hR
  let D := A.deformations hE hR hS
  change GenericEq D.S (D.left δ.val) (D.right δ.val)
  filter_upwards [D.generic δ.val δ.prop] with a ha hroot
  obtain ⟨hequi, hcomm⟩ := ha hroot
  simp only [Deformations.left, Deformations.right]
  rw [L.eq_of_regular regularComparison hreg _ hequi, ← hcomm]
  rfl

/-- Both asymptotic polynomials on any one admissible sequence, before
imposing the regular comparison. -/
theorem recoverUnits (hp : 5 < residueChar F) (T : ShiftArc F U.S) :
    (∃ p, T.Recovers U.shiftedEndoscopic H.endoscopicUnit p) ∧
    (∃ q, T.Recovers U.shiftedTransferred H.transferredUnit q) :=
  ⟨T.exists_recovers _ _ fun δ => (U.unitExpansions hp δ).1,
   T.exists_recovers _ _ fun δ => (U.unitExpansions hp δ).2⟩

/-- Equality in general position identifies the entire polynomial-valued
maps, hence also their specializations. -/
theorem common_of_regular (hp : 5 < residueChar F) (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred) (T : ShiftArc F U.S) :
    ∃ p, T.Recovers U.shiftedEndoscopic H.endoscopicUnit p ∧
      T.Recovers U.shiftedTransferred H.transferredUnit p := by
  obtain ⟨⟨p, hp'⟩, ⟨q, hq⟩⟩ := U.recoverUnits hp T
  have he : p = q := by
    refine LinearMap.ext fun δ => T.unique (hp' δ).2 (hq δ).2 ?_
    filter_upwards [T.near.eventually (U.generic_eq hp hg hr δ), T.regular] with n hn hn'
    exact hn hn'
  exact ⟨p, hp', he.symm ▸ hq⟩

/-- The regular identity is equivalent to having one sequence and one
linear assignment of polynomials recovering both unit forms. -/
theorem common_iff_regular (hp : 5 < residueChar F) (hg : H.Germs) :
    (∃ T : ShiftArc F U.S, ∃ p, T.Recovers U.shiftedEndoscopic H.endoscopicUnit p ∧
      T.Recovers U.shiftedTransferred H.transferredUnit p) ↔
    ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  constructor
  · rintro ⟨T, p, he, ht⟩
    exact H.regular_of_eq (LinearMap.ext fun δ => (he δ).1.symm.trans (ht δ).1)
  · intro hr
    obtain ⟨T⟩ := U.exists_shiftArc hp
    exact ⟨T, U.common_of_regular hp hg hr T⟩

end Unramified.InducedShifts
end Langlands.Endoscopy.Weighted
