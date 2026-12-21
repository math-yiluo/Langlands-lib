import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.SimultaneousTransfer.StableRestriction
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic

/-! # Stable separation by common regular Levi points -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
namespace LeviPerturbation
open private genericRegular uncountableParameters from
  Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

open TopologicalSpace

/-- A cofinite condition on parameters can be met inside the preimage of
any identity neighbourhood, by second countability of the image. -/
private theorem chooseParameter {A H : Type u} [Group A] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] (hA : ¬ Countable A) (φ : A →* H)
    {P : A → Prop} {V : H → Prop} (hP : ∀ᶠ t in cofinite, P t) (hV : ∀ᶠ z in 𝓝 1, V z) :
    ∃ t, P t ∧ V (φ t) := by
  classical
  by_contra! hbad
  let s : Set A := {t | ¬ P t}
  have hs : s.Finite := eventually_cofinite.mp hP
  have : Finite s := hs
  have : Nonempty (Set.range φ) := ⟨φ 1, 1, rfl⟩
  choose d hd using fun n : ℕ => (denseSeq (Set.range φ) n).property
  apply hA
  refine Function.Surjective.countable (f := fun a : ℕ × s => d a.1 * a.2.val) ?_
  intro t
  let e : Set.range φ := ⟨φ t, t, rfl⟩
  have ht : Tendsto (fun u : Set.range φ => u.val⁻¹ * φ t) (𝓝 e) (𝓝 (1 : H)) := by
    have hcont : Continuous (fun u : Set.range φ => u.val⁻¹ * φ t) :=
      continuous_subtype_val.inv.mul continuous_const
    simpa only [e, inv_mul_cancel] using hcont.tendsto e
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (Set.range φ)).mem_nhds (ht.eventually hV)
  have h : (d n)⁻¹ * t ∈ s := by
    intro hp
    apply hbad _ hp
    rw [map_mul, map_inv, hd]
    exact hn
  exact ⟨⟨n, (d n)⁻¹ * t, h⟩, mul_inv_cancel_left _ _⟩

variable {F : Type u} [Field F] {M N : GroupScheme (Spec (CommRingCat.of F))}
  {σ : M ≅ M} {ψ : N ≅ N} {B : Auxiliary σ ψ}
local notation "basePt" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

/-- Equal twisted adjoints upstairs give equal twisted adjoints downstairs. -/
private theorem projectedAdjoint (B : Auxiliary σ ψ) {x y : rationalPoints N}
    (h : adjointAt ψ x = adjointAt ψ y) :
    adjointAt σ (B.project x) = adjointAt σ (B.project y) := by
  have hπ : B.π ≫ (adjointAt σ (B.project x)).hom = B.π ≫ (adjointAt σ (B.project y)).hom := by
    rw [← B.adjointAt_hom_comp_π, ← B.adjointAt_hom_comp_π, h]
  have : Flat B.π.hom.hom.left := B.quotient.1
  have : Surjective B.π.hom.hom.left := B.quotient.2.1
  have : Epi B.π.hom.hom.left := Flat.epi_of_flat_of_surjective _
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_epi B.π.hom.hom.left).mp
  exact congrArg (fun e => e.hom.hom.left) hπ

section Geometric
variable {z : rationalPoints N}

/-- Scheme-theoretic centrality persists over the algebraic closure. -/
private theorem geometricMul (hz : z ∈ (center N).carrier basePt)
    {p q : rationalPoints N} (h : geometricConjugate ψ p q) :
    geometricConjugate ψ (z * p) (z * q) := by
  let b := toAlgebraicClosure F
  let e := baseChangeBasePointsEquiv b N
  let Z := baseChangeBasePoint b N z
  have hcomm (x : rationalPoints ((GroupScheme.baseChange b).obj N)) : x * Z = Z * x := by
    have hc : N.constantPoint z (Over.mk b) ∈ (center N).carrier (Over.mk b) :=
      (center N).comp_mem _ hz
    apply e.injective
    rw [map_mul, map_mul]
    change e x * e (e.symm _) = e (e.symm _) * e x
    rw [e.apply_symm_apply]
    exact (GroupScheme.commute_of_mem_center hc (e x)).eq.symm
  have hm (v : rationalPoints N) :
      baseChangeBasePoint b N (z * v) = Z * baseChangeBasePoint b N v := by
    rw [baseChangeBasePoint, constantPoint_mul, map_mul]
    rfl
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  rw [hm, hm, ← hx]
  let a := (GroupScheme.baseChange b).mapIso ψ
  change x⁻¹ * (Z * baseChangeBasePoint b N p) * rationalPoints.map a.hom x =
    Z * (x⁻¹ * baseChangeBasePoint b N p * rationalPoints.map a.hom x)
  rw [← mul_assoc, hcomm, mul_assoc Z, mul_assoc Z]

/-- Central translation preserves strong regularity in the Levi. -/
private def shift (ψ : N ≅ N) (hz : z ∈ (center N).carrier basePt) : Regular ψ ↪ Regular ψ where
  toFun p := ⟨z * p.val, p.property.map (RegularModel.ofAdjointAt
    (adjointAt_mul_of_mem_center ψ hz p.val))⟩
  inj' _ _ h := Subtype.ext (mul_left_cancel (congrArg Subtype.val h))

/-- Translating each representative produces a transversal of the translated class. -/
private def shiftReps (hz : z ∈ (center N).carrier basePt) {p : Regular ψ}
    (R : StableRepresentatives ψ p) : StableRepresentatives ψ (shift ψ hz p) where
  reps := R.reps.map (shift ψ hz)
  stable := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    exact geometricMul hz (R.stable r hr)
  covers := by
    intro q hq
    have hi := geometricMul (((center N).carrier basePt).inv_mem hz) hq
    change geometricConjugate ψ (z⁻¹ * (z * p.val)) (z⁻¹ * q) at hi
    rw [inv_mul_cancel_left] at hi
    obtain ⟨r, hr, x, hx⟩ := R.covers _ hi
    refine ⟨shift ψ hz r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, x, ?_⟩
    change (rationalTwist ψ).conj x (z * r.val) = q
    rw [rationalTwist_conj_mul ψ hz, hx, mul_inv_cancel_left]
  unique := by
    intro a ha b hb x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hb
    change (rationalTwist ψ).conj x (z * r.val) = z * s.val at hx
    rw [rationalTwist_conj_mul ψ hz] at hx
    exact congrArg (shift ψ hz) (R.unique _ hr _ hs x (mul_left_cancel hx))

end Geometric

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine M.X.left] [IsAffine N.X.left]

/-- Local constancy is uniform for left translations because the support is
compact modulo the kernel of the open projection. -/
private theorem smallTranslations [LocallyOfFiniteType N.X.hom] (A : B.Action)
    {χ : rationalPoints B.C.toGrp →* ℂˣ}
    (g : B.testSpace χ) : ∀ᶠ z in 𝓝 (1 : rationalPoints N), ∀ x, g.val (z * x) = g.val x := by
  obtain ⟨hl, hc, K, hK, hs⟩ := g.property
  have h : ∀ᶠ z in 𝓝 (1 : rationalPoints N), ∀ y ∈ K,
      ∀ x, B.project x = y → g.val (z * x) = g.val x := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨x, rfl⟩ := A.surjective y
    have hloc : ∀ᶠ p : rationalPoints N × rationalPoints N in 𝓝 (1, x),
        g.val (p.1 * p.2) = g.val p.2 := by
      filter_upwards [(hl.comp_continuous (continuous_fst.mul continuous_snd)).eventually_eq (1, x),
        (hl.comp_continuous continuous_snd).eventually_eq ((1 : rationalPoints N), x)] with p hp hq
      have he : g.val (p.1 * p.2) = g.val x := by simpa using hp
      exact he.trans hq.symm
    have hop : IsOpenMap (Prod.map (id : rationalPoints N → rationalPoints N) B.project) :=
      IsOpenMap.id.prodMap A.openMap
    apply mem_of_superset (hop.image_mem_nhds hloc)
    rintro _ ⟨⟨z, t⟩, ht, rfl⟩ w hw
    have hker : w * t⁻¹ ∈ B.project.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, show B.project w = B.project t from hw,
        mul_inv_cancel]
    rw [A.kernel] at hker
    obtain ⟨c, he⟩ := hker
    have hw' : w = B.includeCenter c * t := by rw [he, inv_mul_cancel_right]
    change g.val (z * w) = g.val w
    rw [hw', ← mul_assoc, Subgroup.mem_center_iff.mp (B.central.map_mem_center c), mul_assoc,
      hc, hc, show g.val (z * t) = g.val t from ht]
  have hi : Tendsto (fun z : rationalPoints N => z⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : rationalPoints N)
  filter_upwards [h, hi.eventually h] with z hz hz' x
  by_cases hx : g.val x = 0
  · by_cases hzx : g.val (z * x) = 0
    · exact hzx.trans hx.symm
    simpa only [inv_mul_cancel_left] using (hz' _ (hs _ hzx) _ rfl).symm
  exact hz _ (hs _ hx) _ rfl

/-- Choose a central translation which preserves the test and makes the
chosen point regular in the ambient group. -/
private theorem regularShift [CharZero F] [LocallyOfFiniteType N.X.hom]
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] {φ : J ≅ J} (L : LeviCoordinates φ ψ)
    (A : B.Action) {χ : rationalPoints B.C.toGrp →* ℂˣ} (g : B.testSpace χ) (p : Regular ψ) :
    ∃ (z : rationalPoints N) (hz : z ∈ (center N).carrier basePt),
      shift ψ hz p ∈ L.regular ∧ ∀ x, g.val (z * x) = g.val x := by
  obtain ⟨coch, hc, hg⟩ := genericRegular L p
  obtain ⟨t, ht, hv⟩ := chooseParameter uncountableParameters (rationalPoints.map coch) hg
    (smallTranslations A g)
  exact ⟨rationalPoints.map coch t, hc _ t, ht, hv⟩

variable [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {z : rationalPoints N} (T : Stable B)

/-- Central measure compatibility makes each normalized orbital integral
unchanged under a central translation preserving the test. -/
private theorem normalizedShift (central : T.CentralMeasures) (k : T.Converges)
    (g : B.testSpace T.χ) (hz : z ∈ (center N).carrier basePt)
    (hg : ∀ x, g.val (z * x) = g.val x) (p : Regular ψ) :
    T.normalized k (shift ψ hz p) g = T.normalized k p g := by
  let q := shift ψ hz p
  have hz' : z ∈ Subgroup.center (rationalPoints N) :=
    Subgroup.mem_center_iff.mpr fun x => (commute_of_mem_center hz x).eq.symm
  have hd : sqrtDiscriminant σ (B.project q.val) = sqrtDiscriminant σ (B.project p.val) := by
    have he : adjointAt ψ q.val = adjointAt ψ p.val := adjointAt_mul_of_mem_center ψ hz p.val
    unfold sqrtDiscriminant adjointDifferential
    rw [projectedAdjoint B he]
  obtain ⟨e, he, hm⟩ := central p q ⟨z, hz'⟩ rfl
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (T.measures q).closed 1 e
    (by simpa only [inv_one, one_mul, mul_one] using he) T.dg (T.measures p).dh (T.measures q).dh
    hm (T.measures p).ν (T.measures p).compat
  let R := fun r => B.restriction T.χ T.action r (T.projection r) g
  have hR (a : LeftQuotient (neutralPoints (T.projection p).i)) : R q (u a) = R p a := by
    induction a using Quotient.inductionOn with
    | h y =>
      rw [hu, one_mul]
      change g.val (T.action.act y (z * p.val)) = g.val (T.action.act y p.val)
      obtain ⟨x, rfl⟩ := T.action.surjective y
      rw [T.action.lifted, T.action.lifted, rationalTwist_conj_mul ψ hz, hg]
  change sqrtDiscriminant σ (B.project q.val) * (∫ a, R q a ∂(T.measures q).ν) =
    sqrtDiscriminant σ (B.project p.val) * (∫ a, R p a ∂(T.measures p).ν)
  rw [hd]
  apply congrArg (_ * ·)
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (T.measures q).compat) (R q)).symm.trans ?_
  change (∫ a, R q (u a) ∂(T.measures p).ν) = _
  simp_rw [hR]

/-- The translated transversal computes the chosen stable sum by covariance at one. -/
private theorem orbitalShift [CharZero F] [LocallyOfFiniteType N.X.hom]
    (coh : T.Coherent) (central : T.CentralMeasures)
    (k : T.Converges) (g : B.testSpace T.χ) (hz : z ∈ (center N).carrier basePt)
    (hg : ∀ x, g.val (z * x) = g.val x) (p : Regular ψ) :
    (T.tests k).orbital (shift ψ hz p) g = (T.tests k).orbital p g := by
  let q := shift ψ hz p
  let R := T.representatives p
  have st : geometricConjugate ψ (B.includeCenter 1 * q.val) q.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have rep := stableCovariance M N σ ψ B T coh k q q 1 st (shiftReps hz R) (T.representatives q)
  simp only [map_one, inv_one, Units.val_one, one_smul] at rep
  change (∑ r ∈ (T.representatives q).reps, T.normalized k r) g =
    (∑ r ∈ R.reps, T.normalized k r) g
  rw [rep]
  change (∑ r ∈ R.reps.map (shift ψ hz), T.normalized k r) g = _
  rw [Finset.sum_map, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun r _ => normalizedShift T central k g hz hg r

end LeviPerturbation
open LeviPerturbation

/-- Common regular stable orbital integrals detect the stable Levi quotient. -/
theorem stableSeparation : StableSeparationStatement.{u} := by
  intro F _ _ _ _ _ H J M N _ _ _ _ _ _ _ _ _ θ φ σ ψ E B L T coh central k g hg
  refine (Submodule.mem_iInf (fun i => LinearMap.ker ((T.tests k).orbital i))).mpr fun p => ?_
  change (T.tests k).orbital p g = 0
  obtain ⟨z, hz, hreg, hv⟩ := regularShift L.up T.action g p
  exact (orbitalShift T coh central k g hz hv p).symm.trans (hg ⟨_, hreg⟩)

end Langlands.Endoscopy.SimultaneousTransfer
