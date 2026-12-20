import Langlands.Endoscopy.SimultaneousTransfer.SourceRestriction
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.Characters
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Separation on the Levi from central translates

The ambient-regular Levi points separate the Levi orbital quotient once every Levi-regular
point has central translates arbitrarily close to it that are regular in the ambient space. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- Every Levi-regular point has translates by central points of the Levi, arbitrarily close
to the identity, that are strongly regular in the ambient twisted space. -/
def LeviCentralRegularStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β),
    IsConnectedReductive M → ∀ p : Regular β,
      ∃ᶠ a in 𝓝 (1 : rationalPoints M),
        a ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ∧
        Nonempty (RegularModel α (L.chart.j (a * p.val)))

section Translation

/-- A locally constant function with compact support on a topological group is invariant
under left translation by every element of some neighbourhood of the identity. -/
theorem eventually_forall_mul_eq {A : Type v} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {f : A → ℂ} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∀ᶠ a in 𝓝 (1 : A), ∀ y, f (a * y) = f y := by
  have key : ∀ᶠ a in 𝓝 (1 : A), ∀ y ∈ tsupport f, f (a * y) = f y := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro y _
    have hopen : IsOpen {x | f x = f y} := hf.isOpen_fiber (f y)
    have hmul : Tendsto (fun z : A × A => z.1 * z.2) (𝓝 ((1 : A), y)) (𝓝 ((1 : A) * y)) :=
      (continuous_fst.mul continuous_snd).tendsto ((1 : A), y)
    rw [one_mul] at hmul
    have h1 : ∀ᶠ z : A × A in 𝓝 ((1 : A), y), f (z.1 * z.2) = f y :=
      hmul.eventually (hopen.mem_nhds rfl)
    have h2 : ∀ᶠ z : A × A in 𝓝 ((1 : A), y), f z.2 = f y :=
      (continuous_snd.tendsto ((1 : A), y)).eventually (hopen.mem_nhds rfl)
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2]
  have key' : ∀ᶠ a in 𝓝 (1 : A), ∀ y ∈ tsupport f, f (a⁻¹ * y) = f y := by
    have hinv : Tendsto (fun a : A => a⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using continuous_inv.tendsto (1 : A)
    exact hinv.eventually key
  filter_upwards [key, key'] with a ha ha' y
  by_cases hy : y ∈ tsupport f
  · exact ha y hy
  by_cases hay : a * y ∈ tsupport f
  · have h := ha' (a * y) hay
    rw [inv_mul_cancel_left] at h
    exact h.symm
  rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hay]

end Translation

section Orbital

variable {A : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {X : Type w}

/-- The vanishing of a weighted orbital integral depends only on the subgroup and on the
orbit function: two orbit measures for the same subgroup and the same Haar measure differ
by a positive scalar on the quotient. -/
theorem orbital_eq_zero_of_eq (B : TwistedSpace A X) {p p' : X} {H H' : Subgroup A}
    (hH : H' = H) (h : H ≤ B.centralizer p) (h' : H' ≤ B.centralizer p')
    {dg : Measure A} (m : OrbitMeasure dg H) (m' : OrbitMeasure dg H')
    (ω : A →* ℂˣ) {f f' : X → ℂ} (hf : ∀ x, f' (B.conj x p') = f (B.conj x p))
    (h0 : orbital B p' h' m' ω f' = 0) : orbital B p h m ω f = 0 := by
  subst hH
  have hw : weightedOrbit B p' h' ω f' = weightedOrbit B p h ω f := by
    funext q
    unfold weightedOrbit
    split_ifs with hω
    · induction q using Quotient.inductionOn with
      | _ x =>
        change (ω x : ℂ) * f' (B.conj x p') = (ω x : ℂ) * f (B.conj x p)
        rw [hf x]
    · rfl
  have : LocallyCompactSpace H' := m.closed.locallyCompactSpace
  have : SecondCountableTopology H' :=
    TopologicalSpace.Subtype.secondCountableTopology (H' : Set A)
  obtain ⟨c, -, hdh⟩ := exists_eq_smul_of_isMulRightInvariant m.dh m'.dh
  have hν := IsCompatible.smul_eq_smul m.closed m.compat m'.compat (a := 1) (b := c)
    (one_smul _ _).symm hdh
  rw [one_smul] at hν
  unfold orbital at h0 ⊢
  rw [← hν, integral_smul_nnreal_measure, ← hw, h0, smul_zero]

end Orbital

section Levi

/-- Inner conjugation by a central point over the base is the identity. -/
theorem innerIso_hom_eq_id_of_mem_center {S : Scheme.{u}} {G : GroupScheme S}
    (a : Over.mk (𝟙 S) ⟶ G.X) (ha : a ∈ (center G).carrier (Over.mk (𝟙 S))) :
    (G.innerIso a).hom = 𝟙 G := by
  refine hom_ext_points fun T x => ?_
  rw [Grp.id_hom_hom, comp_innerIso_hom, Category.comp_id]
  have hc : Commute (G.constantPoint a T) x := ha T (Over.homMk T.hom (by simp)) x
  rw [hc.eq, mul_inv_cancel_right]

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}

/-- A central rational point commutes with every rational point. -/
theorem commute_of_mem_center {a : rationalPoints M}
    (ha : a ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (x : rationalPoints M) : Commute a x := by
  have h := ha _ (𝟙 _) x
  rwa [Category.id_comp] at h

/-- Translation by a central point does not change the twisted inner action. -/
theorem adjointAt_mul_of_mem_center (θ : M ≅ M) {a : rationalPoints M}
    (ha : a ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (p : rationalPoints M) : adjointAt θ (a * p) = adjointAt θ p := by
  apply Iso.ext
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom,
    innerIso_hom_eq_id_of_mem_center a ha, Category.comp_id]

/-- Twisted conjugation commutes with translation by a central point. -/
theorem rationalTwist_conj_mul (θ : M ≅ M) {a : rationalPoints M}
    (ha : a ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (x p : rationalPoints M) :
    (rationalTwist θ).conj x (a * p) = a * (rationalTwist θ).conj x p := by
  change x⁻¹ * (a * p) * rationalPoints.map θ.hom x =
    a * (x⁻¹ * p * rationalPoints.map θ.hom x)
  rw [← mul_assoc x⁻¹ a p, ← (commute_of_mem_center ha x⁻¹).eq]
  simp only [mul_assoc]

/-- A regular model at one point is a regular model at every point with the same
twisted inner action. -/
def RegularModel.ofAdjointAt {θ : M ≅ M} {p p' : rationalPoints M}
    (h : adjointAt θ p' = adjointAt θ p) (m : RegularModel θ p) : RegularModel θ p' where
  semisimple := by
    unfold TwistedSemisimple
    rw [h]
    exact m.semisimple
  Z := m.Z
  i := m.i
  represents := by
    rw [h]
    exact m.represents
  commutative := m.commutative
  torus := m.torus

/-- Smooth affine representatives of the same subgroup functor have the same image of
rational points of their identity components. -/
theorem neutralPoints_eq_of_isRepresentedBy {G Z Z' : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] [Smooth Z'.X.hom] [IsAffineHom Z'.X.hom]
    {S : SubgroupFunctor G} {i : Z ⟶ G} {i' : Z' ⟶ G}
    (hi : S.IsRepresentedBy i) (hi' : S.IsRepresentedBy i') :
    neutralPoints i = neutralPoints i' := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine ⟨rationalPoints.map (hi.identityComponentIso hi').hom y, ?_⟩
    rw [← hi.identityComponentIso_hom_comp hi']
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  · rintro _ ⟨y, rfl⟩
    refine ⟨rationalPoints.map (hi'.identityComponentIso hi).hom y, ?_⟩
    rw [← hi'.identityComponentIso_hom_comp hi]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end Levi

/-- MW I.4.11(i) on the Levi, reduced to the existence of ambient-regular central
translates: the normalized orbital integral at a Levi-regular point vanishes as soon as it
vanishes at all ambient-regular points. -/
theorem leviSeparation_of_leviCentralRegular (central : LeviCentralRegularStatement.{u}) :
    LeviSeparationStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ α β L D h f hf
  refine (Submodule.mem_iInf (fun i => LinearMap.ker ((D.tests h).orbital i))).mpr fun p => ?_
  change D.normalized h p f = 0
  obtain ⟨a, ⟨ha, hreg⟩, hinv⟩ :=
    ((central G M α β L D.reductive p).and_eventually
      (eventually_forall_mul_eq f.locallyConstant f.hasCompactSupport)).exists
  have hadj := adjointAt_mul_of_mem_center β ha p.val
  let q : Regular β := ⟨a * p.val, ⟨(D.model p).ofAdjointAt hadj⟩⟩
  have h0 := hf ⟨q, hreg⟩
  change sqrtDiscriminant β (a * p.val) * orbital (rationalTwist β) (a * p.val) (D.le q)
    (D.neutral q) D.ω f = 0 at h0
  change sqrtDiscriminant β p.val * orbital (rationalTwist β) p.val (D.le p)
    (D.neutral p) D.ω f = 0
  have hdisc : sqrtDiscriminant β (a * p.val) = sqrtDiscriminant β p.val := by
    unfold sqrtDiscriminant adjointDifferential
    rw [hadj]
  rw [hdisc] at h0
  rcases mul_eq_zero.mp h0 with h0 | h0
  · rw [h0, zero_mul]
  have hq := (D.model q).represents
  change (endomorphismFixedSubgroup (adjointAt β (a * p.val)).hom).IsRepresentedBy
    (D.model q).i at hq
  rw [hadj] at hq
  rw [orbital_eq_zero_of_eq (rationalTwist β)
    (neutralPoints_eq_of_isRepresentedBy hq (D.model p).represents) (D.le p) (D.le q)
    (D.neutral p) (D.neutral q) D.ω (fun x => ?_) h0, mul_zero]
  rw [rationalTwist_conj_mul β ha]
  exact hinv _

end Langlands.Endoscopy.SimultaneousTransfer
