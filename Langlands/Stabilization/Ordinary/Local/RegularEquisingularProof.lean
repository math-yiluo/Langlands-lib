import Langlands.Stabilization.Ordinary.Local.RegularEquisingular
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular

/-! # Restricting equisingular germs to ambient regular evaluations -/

open CategoryTheory AlgebraicGeometry Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

omit [CharZero F] in
/-- The commutation argument in `LeviCoordinates.centralizer_map_eq` on all test schemes. -/
private theorem centralizer_in_levi (L : SourceLevi X M) (p : rationalPoints M.G)
    (R : RegularModel X.α (L.L.chart.j p)) :
    ∃ j : R.Z ⟶ M.G, j ≫ L.L.levi ≫ L.L.incl = R.i := by
  obtain ⟨ψ, hc, he, hp⟩ := L.L.exists_invariantCocharacter
  have hs : (ψ ≫ L.L.levi ≫ L.L.incl) ≫ (adjointAt X.α (L.L.chart.j p)).hom =
      ψ ≫ L.L.levi ≫ L.L.incl := by
    have h : ψ ≫ (adjointAt M.α p).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    rw [Category.assoc, ← L.L.leviSquare p, ← Category.assoc, h]
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
  have hχ := R.represents.liftOfLE_comp _ hle
  have h : SubgroupFunctor.range R.i ≤ Dynamic.centralizer (ψ ≫ L.L.levi ≫ L.L.incl) := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← hχ]
    intro T x hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    intro V b t
    let : IsCommMonObj R.Z.X := R.commutative
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
      R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
        ((b ≫ a) ≫ R.i.hom.hom)
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  exact ⟨(L.L.leviRepresents ψ hp).liftOfLE R.i h,
    (L.L.leviRepresents ψ hp).liftOfLE_comp R.i h⟩

omit [CharZero F] in
private theorem class_equisingular (L : SourceLevi X M) (i : Regular M.α) (hi : i ∈ L.L.regular) :
    EquisingularClass L false {x | (rationalTwist M.α).IsConjugate ⊤ i.val x} := by
  refine ⟨⟨i.val, ⟨1, Subgroup.mem_top _, ?_⟩, fun q => Iff.rfl⟩, ?_⟩
  · rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]
  rintro _ ⟨x, _, rfl⟩
  obtain ⟨m⟩ := i.property
  obtain ⟨g⟩ := hi
  refine ⟨(m.transport (M.G.innerIso x) (adjointAt_conj _ _ _)).semisimple, ?_⟩
  have hr : Nonempty (RegularModel X.α (L.L.chart.j ((rationalTwist M.α).conj x i.val))) := by
    rw [L.L.j_conj]
    exact ⟨g.transport (X.G.innerIso _) (adjointAt_conj _ _ _)⟩
  obtain ⟨r⟩ := hr
  obtain ⟨j, hj⟩ := centralizer_in_levi L _ r
  exact ⟨r.toSemisimpleModel, identityComponentι r.Z ≫ j, by rw [Category.assoc, hj]⟩

omit [CharZero F] in
private theorem eval_on_orbit (M : SourceSpace F) (i : Regular M.α) :
    M.tests.eval i ∈ onSet (A := M.tests) (schwartzBruhatSubmodule (rationalPoints M.G)).subtype
      id {x | (rationalTwist M.α).IsConjugate ⊤ i.val x} := by
  intro f hf
  let φ : SchwartzBruhat (rationalPoints M.G) := f
  have hz : weightedOrbit (rationalTwist M.α) i.val (M.D.le i) M.D.ω φ = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have he : φ ((rationalTwist M.α).conj g i.val) = 0 := hf _ ⟨g, Subgroup.mem_top _, rfl⟩
      rw [descend_mk, Pi.zero_apply, he, mul_zero]
    · rfl
  change sqrtDiscriminant M.α i.val * orbital (rationalTwist M.α) i.val (M.D.le i)
    (M.D.neutral i) M.D.ω φ = 0
  simp [orbital, hz]

private theorem eval_near (A : Tests.{0,0}) {Y : Type} [TopologicalSpace Y] (p : A.Index → Y)
    (C : Set Y) : Tendsto A.eval (regularNear A p C) (nearClasses A p C) := by
  apply tendsto_lift'.mpr
  intro S hS
  filter_upwards [show p ⁻¹' S ∈ regularNear A p C from preimage_mem_comap hS] with i hi
  apply (le_iSup (fun c : S => geometricAt A (classFilter p c.val)) ⟨p i, hi⟩ :
    geometricAt A (classFilter p (p i)) ≤ supportedOn A p S)
  rw [geometricAt, Submodule.mem_dualAnnihilator]
  intro q hq
  obtain ⟨U, hU, hu⟩ := mem_comap.mp (show ∀ᶠ j in classFilter p (p i), A.eval j q = 0 from hq)
  exact hu (show i ∈ p ⁻¹' U from show p i ∈ U from mem_of_mem_nhds hU)

theorem regularEquisingular : RegularEquisingularStatement := by
  intro F _ _ _ _ _ X M L
  have h (i : Regular M.α) (hi : i ∈ L.L.regular) := class_equisingular L i hi
  have ho (i : Regular M.α) (hi : i ∈ L.L.regular) :
      M.tests.eval i ∈ sourceOver M {x | (rationalTwist M.α).IsConjugate ⊤ i.val x} := by
    let O := {x | (rationalTwist M.α).IsConjugate ⊤ i.val x}
    refine ⟨⟨O, ⟨{i.val}, Set.finite_singleton _, fun x hx => ⟨i.val, rfl, hx⟩⟩,
      eval_on_orbit M i⟩, ?_⟩
    apply onSet_mono _ _ _ (eval_on_orbit M i)
    intro x hx
    refine ⟨x, hx, ((h i hi).2 x hx).1, 1, Subgroup.one_mem _, ?_, TwistedSpace.one_left _ _⟩
    intro n ρ
    rw [map_one, Units.val_one, sub_self]
    exact ⟨1, pow_one _⟩
  have he (i : Regular M.α) (hi : i ∈ L.L.regular) : M.tests.eval i ∈ equisingularSupport L := by
    exact (le_iSup₂_of_le _ (h i hi) le_rfl : sourceOver M _ ≤ equisingularSupport L) (ho i hi)
  constructor
  · intro i hi O
    refine ⟨h i hi, ho i hi, ⟨{⟨i, hi⟩}, Set.finite_singleton _, ?_⟩, he i hi⟩
    apply onSet_mono _ _ _ (eval_on_orbit M i)
    exact fun _ hx => ⟨⟨i, hi⟩, rfl, hx⟩
  intro D
  refine tendsto_inf.mpr ⟨(eval_near M.tests D.index {D.c}).mono_left inf_le_left, ?_⟩
  rw [tendsto_principal]
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall he

end Langlands.Stabilization.Ordinary.Local
