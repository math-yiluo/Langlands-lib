import Langlands.Endoscopy.Weighted.LeviLieClasses
import Langlands.Endoscopy.Weighted.LeviRationalClassesProof
import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Lie.TorusElementCentralizer
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction

/-! # Stabilizers and rational Lie classes for a Levi inclusion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open RationalLie GeometricLie StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

namespace LeviLieClasses

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom R.X.hom] {i : R ⟶ G}

/-- A commutative full stabilizer of a vector coming from the Levi centralizes
its defining split torus, on every test scheme. -/
private theorem centralizer_le {A S : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ G} (ha : IsSplitSubtorus a) (hi : (torusCentralizer a).IsRepresentedBy i)
    (x : Space R) {j : S.toGrp ⟶ G}
    (hj : (Lie.elementCentralizer G (Lie.targetMapLinear i F x).toMul).IsRepresentedBy j) :
    Lie.elementCentralizer G (Lie.targetMapLinear i F x).toMul ≤ torusCentralizer a := by
  have : IsAffineHom A.toGrp.X.hom := ha.1.isAffineHom
  have hA := (Lie.range_le_elementCentralizer_iff_mem_torusCentralizerLie a
    (Lie.targetMapLinear i F x).toMul).mpr (by
      rw [Lie.mem_torusCentralizerLie, ← hi.2]
      exact ⟨x.toMul.val, rfl⟩)
  rw [← hj.2]
  exact range_le_torusCentralizer_of_factor a j (hj.factorHom a hA) (hj.factorHom_comp a hA)

private theorem stabilizer_comap [Mono i.hom.hom] (x : Space R) :
    (stabilizer (rationalPoints G) (Lie.targetMapLinear i F x)).comap (rationalPoints.map i) =
      stabilizer (rationalPoints R) x := by
  ext m
  rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, ← target_smul]
  exact (Lie.targetMapLinear_injective i F).eq_iff

variable {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}

/-- Extending a rational vector commutes with the differential. -/
private theorem extend_target (K : Type) [Field K] [Algebra F K] (i : R ⟶ G) (x : Space R) :
    (extend K G (Lie.targetMapLinear i F x)).val = Lie.targetMapLinear i K (extend K R x).val :=
  (lieKernelHomLinear_map i (Algebra.ofId F K) x).symm

/-- The differential intertwines the geometric adjoint actions. -/
private theorem target_geometric (i : R ⟶ G) (r : Points K R) (v : Additive (lieKernel R K)) :
    Lie.targetMapLinear i K (r • v) =
      (show Points K G from r ≫ i.hom.hom) • Lie.targetMapLinear i K v :=
  lieKernelHomLinear_adjoint i r v

omit [IsAffineHom G.X.hom] [IsAffineHom R.X.hom] in
/-- A lift of a fixed Levi group element is itself fixed. -/
private theorem fixed_lift (hi : (Dynamic.centralizer χ).IsRepresentedBy i)
    (g : Points K G) (hg : g ∈ leviPoints K χ) (hfix : ∀ σ : K ≃ₐ[F] K, σ • g = g) :
    ∃ r : fixedGroup (K ≃ₐ[F] K) (Points K R), r.val ≫ i.hom.hom = g := by
  obtain ⟨r, hr⟩ := SubgroupFunctor.mem_range.mp (hi.2.ge _ hg)
  refine ⟨⟨r, fun σ => ?_⟩, hr⟩
  apply hi.1.right_cancellation
  change (GaloisCocycle.arrow F K σ ≫ r) ≫ i.hom.hom = r ≫ i.hom.hom
  rw [Category.assoc, hr]
  exact hfix σ

/-- Every geometric Levi conjugacy in the source gives one in the ambient space. -/
private theorem image_orbit (hi : (Dynamic.centralizer χ).IsRepresentedBy i)
    {x z : Space R} (h : LieConjugateOver K x z) :
    (extend K G (Lie.targetMapLinear i F z)).val ∈
      orbit (leviPoints K χ) (extend K G (Lie.targetMapLinear i F x)).val := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨r ≫ i.hom.hom, hi.2.le _ ⟨r, rfl⟩⟩, ?_⟩
  change (show Points K G from r ≫ i.hom.hom) •
    (extend K G (Lie.targetMapLinear i F x)).val = (extend K G (Lie.targetMapLinear i F z)).val
  rw [extend_target, extend_target, ← target_geometric]
  exact congrArg (Lie.targetMapLinear i K) hr

variable [LocallyOfFiniteType R.X.hom] [IsGalois F K]

/-- Descend a fixed point of the Levi orbit inside the ambient Lie algebra. -/
private theorem lift_vector (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : Space R)
    (p : RationalPoint (leviPoints K χ) (extend K G (Lie.targetMapLinear i F x))) :
    ∃ z : Space R, LieConjugateOver K x z ∧ (extend K G (Lie.targetMapLinear i F z)).val = p.val := by
  have : Mono i.hom.hom := hi.1
  obtain ⟨r, hr⟩ := p.property.1
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp (hi.2.ge _ r.property)
  let v := (show Points K R from s) • (extend K R x).val
  have hv : Lie.targetMapLinear i K v = p.val := by
    dsimp only [v]
    rw [target_geometric, hs, ← extend_target]
    exact hr
  have hfix : v ∈ fixedPoints (K ≃ₐ[F] K) (Additive (lieKernel R K)) := by
    intro σ
    apply Lie.targetMapLinear_injective i K
    change Lie.targetMapLinear i K (lieKernelMapLinear R σ.toAlgHom v) = _
    rw [lieKernelHomLinear_map, hv]
    exact p.property.2 σ
  obtain ⟨z, hz⟩ := (fixedEquiv K R).surjective ⟨v, hfix⟩
  have he : (extend K R z).val = v := congrArg Subtype.val hz
  exact ⟨z, ⟨s, he.symm⟩, by rw [extend_target, he, hv]⟩

variable [LocallyOfFiniteType G.X.hom]

/-- Surjectivity of the class map gives a rational representative in the source. -/
private theorem cover_orbit (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : Space R)
    (hs : Function.Surjective (leviClassMap K χ (extend K G (Lie.targetMapLinear i F x))))
    (y : Space G) (hy : LieConjugateOver K (Lie.targetMapLinear i F x) y) :
    ∃ z : Space R, LieConjugateOver K x z ∧ y ∈ orbit (rationalPoints G) (Lie.targetMapLinear i F z) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let q : RationalPoint (Points K G) (extend K G (Lie.targetMapLinear i F x)) :=
    ⟨(extend K G y).val, hy, (extend K G y).property⟩
  obtain ⟨c, hc⟩ := hs (Quotient.mk _ q)
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  obtain ⟨z, hz, he⟩ := lift_vector hi x p
  refine ⟨z, hz, (extend_mem_orbit_iff K y _).mp ?_⟩
  rw [he]
  simp only [leviClassMap, Quotient.map_mk] at hc
  exact Quotient.exact hc.symm

/-- Injectivity of the class map reflects rational conjugacy of Levi vectors. -/
private theorem reflect_orbit (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : Space R)
    (hinj : Function.Injective (leviClassMap K χ (extend K G (Lie.targetMapLinear i F x))))
    {y z : Space R} (hy : LieConjugateOver K x y) (hz : LieConjugateOver K x z)
    (h : Lie.targetMapLinear i F y ∈ orbit (rationalPoints G) (Lie.targetMapLinear i F z)) :
    y ∈ orbit (rationalPoints R) z := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine R.X.left := isAffine_of_isAffineHom R.X.hom
  have : Mono i.hom.hom := hi.1
  let := leviGaloisAction K χ
  let p (w : Space R) (hw : LieConjugateOver K x w) :
      RationalPoint (leviPoints K χ) (extend K G (Lie.targetMapLinear i F x)) :=
    ⟨_, image_orbit hi hw, (extend K G (Lie.targetMapLinear i F w)).property⟩
  have he : (Quotient.mk _ (p y hy) : RationalClasses (leviPoints K χ)
      (extend K G (Lie.targetMapLinear i F x))) = Quotient.mk _ (p z hz) := by
    apply hinj
    simp only [leviClassMap, Quotient.map_mk, Quotient.eq]
    exact (extend_mem_orbit_iff K _ _).mpr h
  obtain ⟨g, hg⟩ := Quotient.exact he
  obtain ⟨r, hr⟩ := fixed_lift hi g.val.val g.val.property
    (fun σ => congrArg Subtype.val (g.property σ))
  refine (extend_mem_orbit_iff K y z).mp ⟨r, ?_⟩
  change r.val • (extend K R z).val = (extend K R y).val
  apply Lie.targetMapLinear_injective i K
  rw [target_geometric, hr, ← extend_target, ← extend_target]
  exact hg

end LeviLieClasses

open LeviLieClasses

/-- The full stabilizer lies in the Levi, and the inclusion preserves and
reflects rational classes in the specified geometric Lie orbit. -/
theorem leviLieClasses : LeviLieClassesStatement := by
  intro F K _ _ _ _ _ G R _ _ _ _ hG A a ha i hi x Y r T hY
  obtain ⟨S, j, -, hj⟩ := hY
  have : Mono i.hom.hom := hi.1
  have hC := centralizer_le ha hi x hj
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨ν, hχ⟩ := ha.1.exists_cocharacter_centralizer_eq a
  let χ := CommGroupScheme.groupHom ν ≫ a
  have hlevi : (Dynamic.centralizer χ).IsRepresentedBy i := hχ.symm ▸ hi
  have hstab : isotropy (Points K G) (extend K G Y) ≤ leviPoints K χ := by
    intro g hg
    exact hχ.ge _ (hC _ ((Lie.mem_elementCentralizer_adjoint_iff G Y.toMul g).mpr hg))
  have hbij := leviRationalClasses F K G hG χ _ (extend K G Y) hstab
  refine ⟨?_, stabilizer_comap x, ⟨χ, hχ, hstab, hbij⟩, ?_⟩
  · dsimp only [T, r]
    rw [stabilizer_eq_elementCentralizer]
    exact fun g hg => SubgroupFunctor.mem_range.mp (hi.2.ge _ (hC _ hg))
  · intro I X hX
    refine ⟨fun l => mem_orbit_of_mem_orbit_subgroup (image_orbit hlevi (hX.mem l)), ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, hyz⟩ := cover_orbit hlevi x hbij.2 y hy
      obtain ⟨l, m, hm⟩ := hX.covers z hz
      exact ⟨l, mem_orbit_trans hyz ⟨r m, (target_smul R i m (X l)).symm.trans
        (congrArg (Lie.targetMapLinear i F) hm)⟩⟩
    · intro l k h
      exact hX.separates l k (reflect_orbit hlevi x hbij.1 (hX.mem k) (hX.mem l) h)

end Langlands.Endoscopy.Weighted
