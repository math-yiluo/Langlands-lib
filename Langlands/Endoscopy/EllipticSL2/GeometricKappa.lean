import Langlands.Endoscopy.EllipticSL2.GeometricMeasure
import Langlands.Endoscopy.EllipticSL2.Kappa
import Langlands.Endoscopy.StableOrbit.ParametrizationProof

/-! # Cohomological weights of the elliptic stable orbital family -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2.Geometric

open StableOrbit LocalDuality

variable {F : Type} [Field F] [CharZero F] (K : Type) [Field K] [Algebra F K]
  [IsSepClosure F K] [IsAlgClosed K] {d : F} [Fact (¬ IsSquare d)] {z : Torus d}

set_option maxHeartbeats 900000

/-- Identify the neutral fibre of stabilizer cohomology with norm-one cohomology
by matching the classes of the very same transporters. -/
theorem exists_normEquiv (ht : TransporterStatement.{0}) (hz : z.val.val.im ≠ 0) :
    ∃ e : StableOrbit.Kernel (SL(2, K)) (base K z) ≃ NormOneH1 F (Extension d) K,
      ∀ (g : Transporter (SL(2, K)) (base K z)) (c : NormOneH1 F (Extension d) K),
        IsTransporterClass F K d g.val c ↔
          ∃ k, k.val = invariant _ _ (action_lc F K) g ∧ e k = c := by
  obtain ⟨inv, hsur, hconj, hgeom, _⟩ := ht F K d z hz
  let m : matrixClasses z → NormOneH1 F (Extension d) K :=
    Quotient.lift inv (fun x y h => (hconj x y).mpr h)
  have hm : Function.Bijective m := by
    constructor
    · intro x y
      induction x using Quotient.ind with
      | _ x =>
        induction y using Quotient.ind with
        | _ y => exact fun he => Quotient.sound ((hconj x y).mp he)
    · intro c
      obtain ⟨x, hx⟩ := hsur c
      exact ⟨Quotient.mk _ x, hx⟩
  obtain ⟨p, hp⟩ := parametrization (K ≃ₐ[F] K) (SL(2, K)) (Point K) (base K z) (action_lc F K)
  let r := (classesEquiv K hz).trans p
  let e := r.symm.trans (Equiv.ofBijective m hm)
  refine ⟨e, ?_⟩
  intro g c
  obtain ⟨x, hx⟩ := (pointEquiv K hz).surjective ⟨g.val • (base K z).val, ⟨g.val, rfl⟩, g.property⟩
  have he : g.val • (base K z).val = (point F K x.val).val := congrArg Subtype.val hx.symm
  have hcl : classesEquiv K hz (Quotient.mk _ x) = rationalClass _ _ g :=
    congrArg (Quotient.mk _) hx
  let k := r (Quotient.mk _ x)
  have hk : k.val = invariant _ _ (action_lc F K) g := by
    apply Subtype.ext
    change (p (classesEquiv K hz (Quotient.mk _ x))).val.val = _
    rw [hcl, hp]
    rfl
  have hek : e k = inv x := by
    change m (r.symm (r (Quotient.mk _ x))) = inv x
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hgeom x g.val (congrArg Point.mat he), ← hek]
  constructor
  · exact fun hc => ⟨k, hk, hc.symm⟩
  · rintro ⟨k', hk', rfl⟩
    exact congrArg e (Subtype.ext (hk'.trans hk.symm))

/-- The equivalence is specified on all transporter classes by `exists_normEquiv`. -/
def normEquiv (ht : TransporterStatement.{0}) (hz : z.val.val.im ≠ 0) :
    StableOrbit.Kernel (SL(2, K)) (base K z) ≃ NormOneH1 F (Extension d) K :=
  (exists_normEquiv K ht hz).choose

variable (ht : TransporterStatement.{0}) (hz : z.val.val.im ≠ 0)
  (pairing : NormOneH1 F (Extension d) K → ℂˣ → Prop)

open Classical in
/-- Evaluate a pairing on the kernel, using zero off the kernel or if there is no value. -/
def pairedWeight (ht : TransporterStatement.{0}) (hz : z.val.val.im ≠ 0)
    (pairing : NormOneH1 F (Extension d) K → ℂˣ → Prop) :
    LocallyConstantH1 (K ≃ₐ[F] K) (isotropy (SL(2, K)) (base K z)) → ℂ :=
  Function.extend (fun k : StableOrbit.Kernel (SL(2, K)) (base K z) => k.val)
    (fun k => if h : ∃ v, pairing (normEquiv K ht hz k) v then (h.choose : ℂ) else 0)
    (fun _ => 0)

theorem pairedWeight_eq (hp : ReadsClassSign F K d pairing)
    (δ : SL(2, F)) (hδ : δ.val.trace = (embed d z).val.trace)
    (g : Transporter (SL(2, K)) (base K z))
    (hg : g.val • (base K z).val = (point F K δ).val) :
    pairedWeight K ht hz pairing (invariant _ _ (action_lc F K) g) = classSign z δ := by
  obtain ⟨c, ⟨hc, hv, hval⟩, _⟩ := (hp z hz δ hδ).2 g.val (congrArg Point.mat hg)
  obtain ⟨k, hk, he⟩ := ((exists_normEquiv K ht hz).choose_spec g c).mp hc
  change normEquiv K ht hz k = c at he
  rw [← hk, pairedWeight, Function.Injective.extend_apply Subtype.val_injective, he, dite_eq_left hv]
  exact (hval hv.choose).mp hv.choose_spec

variable [TopologicalSpace F] {u : Fˣ} (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
  (ν : OrbitMeasures z u) (f : SL(2, F) → ℂ)

theorem kappa_sum (hp : ReadsClassSign F K d pairing) :
    letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
    kappaOrbitalIntegral _ _ (action_lc F K) (family K hl hz hu ν)
      (pairedWeight K ht hz pairing) (test K f) = orbitalDifference ν f := by
  let _ := Finite.of_equiv Bool (twoClasses K hl hz hu)
  let _ := Fintype.ofFinite (RationalClasses (SL(2, K)) (base K z))
  unfold kappaOrbitalIntegral
  rw [← orbitSum_classSign ν f hl hz hu, orbitSum, ← Equiv.sum_comp (twoClasses K hl hz hu)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [family_integral, Equiv.symm_apply_apply]
  congr 1
  change pairedWeight K ht hz pairing (invariant _ _ (action_lc F K)
    (representative K hz u ((twoClasses K hl hz hu).symm (twoClasses K hl hz hu i)))) = _
  rw [Equiv.symm_apply_apply]
  exact pairedWeight_eq K ht hz pairing hp _ (orbitRep_trace z u i) _ (endpoint K hz u i)

theorem factor_sum (hp : ReadsClassSign F K d pairing) (v : AbsoluteValue F ℝ) (L : ℂ) :
    letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
    orbitSum ν f (factor v L z) = baseFactor v L z *
      kappaOrbitalIntegral _ _ (action_lc F K) (family K hl hz hu ν)
        (pairedWeight K ht hz pairing) (test K f) := by
  rw [kappa_sum K ht hz pairing hl hu ν f hp, orbitSum_factor ν f hl hz hu]

section Specializations

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

set_option backward.isDefEq.respectTransparency false in
theorem real_sum (ht : TransporterStatement.{0}) (hc : LocalStatement) (hk : KappaStatement)
    {d : ℝ} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[ℝ] ℂ)
    {z : Torus d} (hz : z.val.val.im ≠ 0) {u : ℝˣ} (hu : u ∉ normSubgroup d)
    (ν : OrbitMeasures z u) (f : SL(2, ℝ) → ℂ) :
    let s := quadraticKappa ℝ (Extension d) ℂ (by apply QuadraticAlgebra.finrank_eq_two) τ
    letI := Finite.of_equiv Bool (twoClasses ℂ (hc.2.1 d).1 hz hu)
    kappaOrbitalIntegral _ _ (action_lc ℝ ℂ) (family ℂ (hc.2.1 d).1 hz hu ν)
      (pairedWeight ℂ ht hz (HasRealNormValue (Extension d) s)) (test ℂ f) = orbitalDifference ν f :=
  kappa_sum ℂ ht hz _ (hc.2.1 d).1 hu ν f (hk.2 d τ)

set_option backward.isDefEq.respectTransparency false in
theorem nonarchimedean_sum (ht : TransporterStatement.{0}) (hc : LocalStatement) (hk : KappaStatement)
    [ValuativeRel F] [IsNonarchimedeanLocalField F] (τ : Extension d →ₐ[F] K) :
    let T := WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)
    let s := quadraticKappa F (Extension d) K (by apply QuadraticAlgebra.finrank_eq_two) τ
    letI := Finite.of_equiv Bool (twoClasses K (hc.1 F d).1 hz hu)
    kappaOrbitalIntegral _ _ (action_lc F K) (family K (hc.1 F d).1 hz hu ν)
      (pairedWeight K ht hz (HasTorusValue F K T s)) (test K f) = orbitalDifference ν f :=
  kappa_sum K ht hz _ (hc.1 F d).1 hu ν f (hk.1 F K d τ)

end Specializations

end Langlands.Endoscopy.EllipticSL2.Geometric
