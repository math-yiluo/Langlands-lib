import Langlands.Stabilization.Ordinary.HeightRowIntegrals
import Langlands.Stabilization.Ordinary.HeightRows
import Langlands.Stabilization.Geometric.RegularOrbitLevels

/-! # Stable orbital evaluation of an ordinary target row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.Stabilization.Ordinary.RealizedTests
open Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.HeightRows

attribute [local instance] Component.pointTopology
attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

/-- The frame acts by the identity from a component to itself. The ordinary
geometric conjugator over the algebraic closure thus works in every frame. -/
private theorem same_component {k : Type} [Field k] [CharZero k] (M : MultipleGroup k)
    (i : M.Index) (x y : (M.component i).points)
    (h : geometricConjugate (Iso.refl (M.component i).G) x y) :
    M.GeometricallyConjugate (i := i) (j := i) x y := by
  let G := (M.component i).G
  let b := toAlgebraicClosure k
  obtain ⟨g, hg⟩ := h
  change g⁻¹ * baseChangeBasePoint b G x *
    (rationalPoints.map ((GroupScheme.baseChange b).map (𝟙 G)) g) =
    baseChangeBasePoint b G y at hg
  simp only [(GroupScheme.baseChange b).map_id, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id] at hg
  have he := congrArg (baseChangeBasePointsEquiv b G) hg
  rw [map_mul, map_mul, map_inv] at he
  simp only [baseChangeBasePoint, MulEquiv.apply_symm_apply] at he
  unfold MultipleGroup.GeometricallyConjugate
  intro a f _
  have hs : (f.ψ i i).toFun (𝟙 _) (a ≫ y) = a ≫ y :=
    ((f.ψ i i).toFun (𝟙 _)).injective (f.comp i i i (𝟙 _) (a ≫ y)).symm
  rw [hs]
  refine isConj_iff.mpr ⟨(baseChangeBasePointsEquiv b G g)⁻¹, ?_⟩
  erw [inv_inv]
  exact he

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  (T : TransferSetup R ζ) (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V)

include harch in
/-- All products of rational representatives of a stable tuple in the height
subgroup belong to it, as do all their conjugates. -/
theorem targetConj_mem (b : T.target.Target) (y : TargetTuple T V)
    (hy : y.points.2 ∈ T.central.torus.domain V y.points.1)
    (r : TargetTuple T V) (hr : r ∈ targetReps T V b y) (q : TargetCosets T V r) :
    (targetConj T V r q).2 ∈ T.central.torus.domain V (targetConj T V r q).1 := by
  have hr' : r.points.2 ∈ T.central.torus.domain V r.points.1 := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    let i := T.aux.index
    let M := T.aux.H
    change (fun v => (y v).2.val) ∈ T.central.torus.domain V (M.indices V i) at hy
    change (fun v => (s v).val) ∈ T.central.torus.domain V (M.indices V i)
    erw [T.central.torus.domain_indices harch, GlobalCentralTorus.componentDomain,
      Subgroup.mem_comap] at hy ⊢
    suffices M.height V i (fun v => (y v).2.val) = M.height V i (fun v => (s v).val) by
      erw [← this]
      exact hy
    change (∏ v : V, M.localHeight i v.val (y v).2.val) =
      ∏ v : V, M.localHeight i v.val (s v).val
    refine Finset.prod_congr rfl fun v _ => M.localHeight_conj i v.val _ _ ?_
    exact same_component (M.localGroup v.val).toMultipleGroup ((M.localization v.val).index i)
      (y v).2.val (s v).val
      (((b.atPlace v.val).R (y v).1 (y v).2).stable (s v) (Fintype.mem_piFinset.mp hs v))
  let g : T.aux.H.ComponentPoints V r.points.1 := fun v => (q v).out
  have he : (targetConj T V r q).2 = g⁻¹ * r.points.2 * g := by
    funext v
    change ((T.target v.val).ordinary (r v).1).orbitFunction (r v).2.val id (q v) = _
    conv_lhs => rw [← Quotient.out_eq (q v)]
    rfl
  rw [he]
  have hm := (domain_normal T.central.torus V r.points.1).conj_mem _ hr' g⁻¹
  rw [inv_inv] at hm
  exact hm

/-- Split a sum over tuples, keeping all infinite coordinates in a single factor. -/
private theorem sum_places {X : V → Type} (s : ∀ v, Finset (X v))
    (a : (∀ w, X ⟨.inl w, harch w⟩) → ℂ)
    (f : ∀ p : V.toRight, X ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ → ℂ) :
    (∑ r ∈ Fintype.piFinset s, a (fun w => r ⟨.inl w, harch w⟩) *
      ∏ p : V.toRight, f p (r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)) =
    (∑ t ∈ Fintype.piFinset (fun w => s ⟨.inl w, harch w⟩), a t) *
      ∏ p : V.toRight, ∑ t ∈ s ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩, f p t := by
  rw [Finset.prod_univ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun r _ => (fun w => r ⟨.inl w, harch w⟩,
    fun p => r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun w => Fintype.mem_piFinset.mp hr _,
      Fintype.mem_piFinset.mpr fun p => Fintype.mem_piFinset.mp hr _⟩
  · intro r _ t _ he
    funext v
    rcases v with ⟨w | p, hv⟩
    · exact congrFun (Prod.mk.inj he).1 w
    · exact congrFun (Prod.mk.inj he).2 ⟨p, Finset.mem_toRight.mpr hv⟩
  · rintro ⟨u, t⟩ ht
    obtain ⟨hu, ht⟩ := Finset.mem_product.mp ht
    let r : ∀ v, X v
      | ⟨.inl w, _⟩ => u w
      | ⟨.inr p, hp⟩ => t ⟨p, Finset.mem_toRight.mpr hp⟩
    refine ⟨r, Fintype.mem_piFinset.mpr ?_, rfl⟩
    rintro ⟨w | p, hv⟩
    · exact Fintype.mem_piFinset.mp hu w
    · exact Fintype.mem_piFinset.mp ht ⟨p, Finset.mem_toRight.mpr hv⟩

/-- The sum of the products of classical integrals gives the product of the
stable classical sums, with the joint sum at infinity. -/
private theorem sum_classical (b : T.target.Target) (y : TargetTuple T V)
    (u : T.target.infinite.Test) (f : ∀ p : V.toRight, (T.target (.inr p.val)).Test) :
    (∑ r ∈ targetReps T V b y,
      b.joint.classical (fun w => r ⟨.inl w, harch w⟩) u *
        ∏ p : V.toRight, (b.atPlace (.inr p.val)).toOrbitalInputs.classical
          (r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩) (f p)) =
    InfiniteData.stableClassical (A := T.target.infinite) (fun w => b.atPlace (.inl w))
      b.joint (fun w => y ⟨.inl w, harch w⟩) u *
      ∏ p : V.toRight, (b.atPlace (.inr p.val)).classical
        (y ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩) (f p) := by
  let s (v : V) := ((b.atPlace v.val).R (y v).1 (y v).2).reps
  rw [targetReps, Finset.sum_image]
  · simp only [InfiniteData.stableClassical, LocalTestData.StableInputs.classical,
      LocalTestData.Measures.stableClassical, LinearMap.sum_apply]
    exact sum_places V harch s
      (fun t => b.joint.classical (fun w => ⟨(y ⟨.inl w, harch w⟩).1, t w⟩) u)
      (fun p t => (b.atPlace (.inr p.val)).toOrbitalInputs.classical
        ⟨(y ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩).1, t⟩ (f p))
  · intro r _ t _ h
    funext v
    exact eq_of_heq (Sigma.mk.inj (congrFun h v)).2

/-- Expand the target functional in classical orbital integrals with the
weight of the initial tuple. -/
private theorem targetRow_tprod {T : TransferSetup R ζ} (D : TransferData T)
    (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V) (j : Row D V)
    (g : ∀ i : ↥(blocks V), T.target.Local i) :
    targetRow D V j (PiTensorProduct.tprod ℂ g) =
      targetWeight T V (rowTarget D V j) * ∑ r ∈ targetReps T V D.stable (rowTarget D V j),
        D.stable.joint.classical (fun w => r ⟨.inl w, harch w⟩) (g ⟨none, none_mem_blocks V⟩) *
          ∏ p : V.toRight, (D.stable.atPlace (.inr p.val)).toOrbitalInputs.classical
            (r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)
            (g ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩) := by
  refine (D.stable.family.orbitalAt_tprod (blocks V) (fun i => (j i).val) g).trans ?_
  rw [LocalLabels.prod_blocks,
    sum_classical T V harch D.stable (rowTarget D V j) (g ⟨none, none_mem_blocks V⟩)
      (fun p => g ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩),
    targetWeight, LocalLabels.prod_places harch, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

private theorem joint_orbit (y : T.target.infinite.Index)
    (f : T.target.infinite.Test) (q : InfiniteData.Cosets y) :
    (TargetLevels.joint T f (fun w => T.aux.localIndex (.inl w))).val
      (InfiniteData.point y q) = InfiniteData.restrictOrbit y f q := by
  rw [TargetLevels.joint_apply]
  have e : (fun w => (y w).1) = (fun _ => ()) := Subsingleton.elim _ _
  exact congrArg (fun i : T.target.infinite.Label => (f i).val (InfiniteData.point y q)) e.symm

private theorem place_orbit (v : Place F) (y : (T.target v).Index) (f : (T.target v).Test)
    (q : LeftQuotient ((T.target v).stabilizer y.1 y.2)) :
    (TargetLevels.place T v f (T.aux.localIndex v)).val
      (((T.target v).ordinary y.1).orbitFunction y.2.val id q) =
      (T.target v).restrictOrbit y.1 y.2 f q := by
  rw [TargetLevels.place_apply]
  rcases y with ⟨⟨⟩, s⟩
  induction q using Quotient.inductionOn with | h x => rfl

/-- The orbit restrictions of a joint test and the finite tests have integrable
product. Its integral is the product of the unweighted orbital integrals. -/
private theorem classical_blocks (A : PlaceTests F) (b : A.Target)
    (hσ : ∀ v : V, SigmaFiniteQuotients (b.atPlace v.val).measures)
    (r : ∀ v : V, (A v.val).Index) (u : A.infinite.Test)
    (f : ∀ p : V.toRight, (A (.inr p.val)).Test) :
    let y : A.infinite.Index := fun w => r ⟨.inl w, harch w⟩
    let z := fun p : V.toRight => r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩
    let H := fun q : ∀ v : V, LeftQuotient ((A v.val).stabilizer (r v).1 (r v).2) =>
      InfiniteData.restrictOrbit y u (fun w => q ⟨.inl w, harch w⟩) *
        ∏ p : V.toRight, (A (.inr p.val)).restrictOrbit (z p).1 (z p).2 (f p)
          (q ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)
    let measures := fun v : V => (b.atPlace v.val).measures.quotient (r v).1 (r v).2
    Integrable H (Measure.pi measures) ∧
      (∫ q, H q ∂Measure.pi measures) = b.joint.classical y u *
        ∏ p : V.toRight, (b.atPlace (.inr p.val)).toOrbitalInputs.classical (z p) (f p) := by
  intro y z H measures
  have : ∀ v, SigmaFinite (measures v) := fun v => hσ v (r v)
  exact integral_blocks harch (X := fun v : V =>
    LeftQuotient ((A v.val).stabilizer (r v).1 (r v).2)) measures
    (InfiniteData.restrictOrbit y u)
    (fun p => (A (.inr p.val)).restrictOrbit (z p).1 (z p).2 (f p))
    (b.joint.converges y u)
    (fun p => (b.atPlace (.inr p.val)).converges (z p).1 (z p).2 (f p))

/-- Integrate a realized test on a rational orbit contained in the domain.
The resulting linear form has the block product formula on pure tensors. -/
private theorem classical_form (b : T.target.Target)
    (hσ : ∀ v : V, SigmaFiniteQuotients (b.atPlace v.val).measures)
    (r : TargetTuple T V)
    (hr : ∀ q, (targetConj T V r q).2 ∈ T.central.torus.domain V (targetConj T V r q).1) :
    ∃ L : T.target.At V →ₗ[ℂ] ℂ,
      (∀ g, L g = targetClassical T V b r (targetRealize T V harch g)) ∧
      ∀ g : ∀ i : ↥(blocks V), T.target.Local i, L (PiTensorProduct.tprod ℂ g) =
        b.joint.classical (fun w => r ⟨.inl w, harch w⟩) (g ⟨none, none_mem_blocks V⟩) *
          ∏ p : V.toRight, (b.atPlace (.inr p.val)).toOrbitalInputs.classical
            (r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)
            (g ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩) := by
  let measures := fun v : V => (b.atPlace v.val).measures.quotient (r v).1 (r v).2
  let x : TargetCosets T V r → T.central.torus.Domain V := fun q =>
    ⟨(targetConj T V r q).1, ⟨(targetConj T V r q).2, hr q⟩⟩
  let E : T.target.At V →ₗ[ℂ] (TargetCosets T V r → ℂ) :=
    LinearMap.pi fun q => (LinearMap.proj (x q)).comp (targetRealize T V harch)
  let y : T.target.infinite.Index := fun w => r ⟨.inl w, harch w⟩
  let z := fun p : V.toRight => r ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩
  have pure (g : ∀ i : ↥(blocks V), T.target.Local i) :
      Integrable (E (PiTensorProduct.tprod ℂ g)) (Measure.pi measures) ∧
      (∫ q, E (PiTensorProduct.tprod ℂ g) q ∂Measure.pi measures) =
        b.joint.classical y (g ⟨none, none_mem_blocks V⟩) *
          ∏ p : V.toRight, (b.atPlace (.inr p.val)).toOrbitalInputs.classical (z p)
            (g ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩) := by
    let u : T.target.infinite.Test := g ⟨none, none_mem_blocks V⟩
    let f : ∀ p : V.toRight, (T.target (.inr p.val)).Test := fun p =>
      g ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩
    let U := InfiniteData.restrictOrbit y u
    let P := fun p : V.toRight =>
      (T.target (.inr p.val)).restrictOrbit (z p).1 (z p).2 (f p)
    have he : E (PiTensorProduct.tprod ℂ g) = fun q =>
        U (fun w => q ⟨.inl w, harch w⟩) *
          ∏ p : V.toRight, P p (q ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩) := by
      funext q
      change targetRealize T V harch (PiTensorProduct.tprod ℂ g) (x q) = _
      rw [targetRealize_tprod, LocalLabels.prod_blocks]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl ?_)
      · exact joint_orbit T y u (fun w => q ⟨.inl w, harch w⟩)
      · intro p _
        exact place_orbit T (.inr p.val) (z p) (f p)
          (q ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩)
    rw [he]
    exact classical_blocks V harch T.target b hσ r u f
  have hi : ∀ g, Integrable (E g) (Measure.pi measures) := by
    intro g
    induction g using PiTensorProduct.induction_on with
    | smul_tprod c g => rw [map_smul]; exact (pure g).1.smul c
    | add _ _ hf hg => rw [map_add]; exact hf.add hg
  refine ⟨integrateForms (Measure.pi measures) E hi, ?_, fun g => (pure g).2⟩
  intro g
  change (∫ q, E g q ∂Measure.pi measures) = _
  unfold targetClassical
  congr 1
  funext q
  rw [extendDomain, dite_eq_left (hr q)]
  rfl

/-- The target transfer row on the height domain is the stable orbital
integral of the realized auxiliary test. -/
theorem targetRowStatement : TargetRowStatement := by
  intro F _ _ S d Z R ζ T D V harch hσ j hj g
  let y := rowTarget D V j
  have hex (r : TargetTuple T V) (hr : r ∈ targetReps T V D.stable y) :=
    classical_form T V harch D.stable hσ r (targetConj_mem T V harch D.stable y hj r hr)
  choose! L he hp using hex
  have hrow : targetRow D V j =
      targetWeight T V y • ∑ r ∈ targetReps T V D.stable y, L r := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      targetRow_tprod D V harch, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
    exact congrArg (targetWeight T V y * ·) (Finset.sum_congr rfl fun r hr => (hp r hr f).symm)
  rw [hrow, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, targetStable]
  exact congrArg (targetWeight T V y * ·) (Finset.sum_congr rfl fun r hr => he r hr g)

end Langlands.Stabilization.Ordinary.HeightRows
