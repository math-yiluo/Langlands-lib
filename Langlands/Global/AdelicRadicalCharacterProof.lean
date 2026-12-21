import Langlands.Global.AdelicRadicalCharacterStatement
import Langlands.Global.InfiniteAdelicRealTrace
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Lattice
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.DominantCombinationInclusions
import Langlands.Representation.Geometric.RepresentedGeometricLemmaDynamicRealization

/-! # Triviality of continuous characters on adelic unipotent radicals -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MonoidalCategory NumberField IsDedekindDomain Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme GroupScheme.AffineLine CompletionPadic RankinSelbergGlobal.SchwartzBruhatProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace RadicalCharacter

variable (F : Type) [Field F] [NumberField F]

private theorem zero_mem_closure_units :
    (0 : AdeleRing (𝓞 F) F) ∈ closure {x | IsUnit x} := by
  apply mem_closure_iff_nhds.mpr
  intro W hW
  change W ∈ 𝓝 ((0 : InfiniteAdeleRing F), (0 : FiniteAdeles F)) at hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  let := InfiniteAdelicGroupPoints.realAlgebra F
  have hc : Continuous (algebraMap ℝ (InfiniteAdeleRing F)) := by
    apply continuous_pi
    intro v
    let := InfinitePlaceGroupPoints.completionRCLike F v
    exact continuous_algebraMap ℝ v.Completion
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, algebraMap ℝ (InfiniteAdeleRing F) t ∈ U :=
    (hc.tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds hU
  obtain ⟨t, ht, ht'⟩ := (hr.and (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  obtain ⟨m, hm⟩ := exists_finiteLattice_subset hV
  obtain ⟨x, hx, hxm⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger
    (Units.ne_zero (Hecke.latticeIdeal m))
  let y := algebraMap (𝓞 F) F x
  have hy : y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hx
  have hmem : algebraMap F (FiniteAdeles F) y ∈ finiteLattice m :=
    (Hecke.mem_latticeIdeal_iff_forall_mem m y).mp hxm
  refine ⟨(algebraMap ℝ (InfiniteAdeleRing F) t, algebraMap F (FiniteAdeles F) y),
    hUV ⟨ht, hm hmem⟩, Prod.isUnit_iff.mpr ?_⟩
  exact ⟨(isUnit_iff_ne_zero.mpr (ne_of_gt (show (0 : ℝ) < t from ht'))).map _, (isUnit_iff_ne_zero.mpr hy).map _⟩

section Polynomial

variable {S : Scheme.{0}} {A : CommRingCat.{0}} (f : Spec A ⟶ S)

private def sectionAt (x : A) : Over.mk f ⟶ Over.mk f ⊗ scheme S :=
  lift (𝟙 _) ((homEquiv (Over.mk f)).symm ((Scheme.ΓSpecIso A).inv x))

private def specialization (x : A) : Over.mk f ⟶ polynomialScheme f :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))) (by
    change Spec.map _ ≫ Spec.map (polynomialC A) ≫ f = f
    have h : polynomialC A ≫ CommRingCat.ofHom (Polynomial.evalRingHom x) = 𝟙 A := by
      ext a
      exact Polynomial.eval_C
    rw [← Category.assoc, ← Spec.map_comp, h, Spec.map_id, Category.id_comp])

private theorem specialize (x : A) :
    specialization f x ≫ polynomialPoint f = sectionAt f x := by
  rw [sectionAt, polynomialPoint, comp_lift]
  congr 1
  · apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x)) ≫ Spec.map (polynomialC A) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact Polynomial.eval_C
  · apply AffineLine.hom_ext
    rw [homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv Polynomial.X) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso A).inv Polynomial.eval_X

private theorem eval_coord {Y : Over S} (e : Over.mk f ⊗ scheme S ⟶ Y)
    (a : Γ(Y.left, ⊤)) (x : A) :
    ((sectionAt f x ≫ e).left.appTop ≫ (Scheme.ΓSpecIso A).hom) a =
      Polynomial.eval x (((polynomialPoint f ≫ e).left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom) a) := by
  rw [← specialize, Category.assoc, Over.comp_left, Scheme.Hom.comp_appTop, Category.assoc]
  change (_ ≫ (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))).appTop ≫
    (Scheme.ΓSpecIso A).hom) a = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

private theorem at_zero {Y : Over S} (e : Over.mk f ⊗ scheme S ⟶ Y) :
    sectionAt f 0 ≫ e = Dynamic.evalZero e := by
  have he : (homEquiv (Over.mk f)).symm ((Scheme.ΓSpecIso A).inv 0) =
      toUnit _ ≫ zeroSection S := by
    apply AffineLine.hom_ext
    rw [Equiv.apply_symm_apply, homEquiv_comp_zeroSection, map_zero]
  rw [sectionAt, he]
  rfl

private theorem at_unit {G : GroupScheme S} (χ : (Gm S).toGrp ⟶ G)
    {g : Over.mk f ⟶ G.X} {e : Over.mk f ⊗ scheme S ⟶ G.X}
    (he : Dynamic.IsOrbitExtension χ g e) (x : Aˣ) :
    ∃ z : Over.mk f ⟶ G.X, sectionAt f x.val ≫ e = z * g * z⁻¹ := by
  let w := (Gm.pointsEquiv S (Over.mk f)).symm
    (Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom x)
  have hw : (homEquiv (Over.mk f)).symm ((Scheme.ΓSpecIso A).inv x.val) =
      w ≫ unitInclusion S := by
    apply AffineLine.hom_ext
    rw [Equiv.apply_symm_apply, homEquiv_comp_unitInclusion]
    simp only [w, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨w ≫ χ.hom.hom, ?_⟩
  rw [sectionAt, hw, ← lift_whiskerLeft, Category.assoc, he, Dynamic.lift_comp_orbit]

end Polynomial

private theorem trivial (G : GroupScheme (Spec (CommRingCat.of F)))
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (ω : AdelicGroupPoints F G →* Circle) (hc : Continuous ω)
    (g : AdelicGroupPoints F G) (hg : g ∈ (Dynamic.unipotent χ).carrier _) : ω g = 1 := by
  let A := CommRingCat.of (AdeleRing (𝓞 F) F)
  let f : Spec A ⟶ Spec (CommRingCat.of F) := Spec.map (CommRingCat.ofHom (algebraMap F A))
  obtain ⟨e, he, he0⟩ := (Dynamic.mem_unipotent χ).mp hg
  let v : AdeleRing (𝓞 F) F → AdelicGroupPoints F G := fun x => sectionAt f x ≫ e
  have hv : Continuous v := by
    refine (G.continuous_affinePoints_iff _ _).mpr fun a => ?_
    exact (Polynomial.continuous (((polynomialPoint f ≫ e).left.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom) a)).congr
        (fun x => (eval_coord f e a x).symm)
  have hclosed : IsClosed {x | ω (v x) = ω g} := isClosed_eq (hc.comp hv) continuous_const
  have hsub : {x | IsUnit x} ⊆ {x | ω (v x) = ω g} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := at_unit f χ he x
    change ω (sectionAt f x.val ≫ e) = ω g
    rw [hz, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have h : ω (v 0) = ω g := closure_minimal hsub hclosed (zero_mem_closure_units F)
  have h0 : v 0 = 1 := (at_zero f e).trans he0
  rw [← h, h0, map_one]

end RadicalCharacter

/-- A continuous character is trivial on the adelic radical. For an automorphic
character the rational image of any group mapping into the parabolic is killed as well. -/
theorem adelicRadicalCharacter : AdelicRadicalCharacterStatement := by
  intro F _ _ G P U p r ω hG hp hr hc
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G hG P p hp.isClosedSubgroup).mp hp
  have hu (u : AdelicGroupPoints F U) : ω (map F U G (r ≫ p) u) = 1 := by
    apply RadicalCharacter.trivial F G χ ω hc
    rw [← radical_range_eq_dynamic_unipotent hG hp hr χ hχ]
    exact SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩
  refine ⟨hu, fun hω M l => sup_le ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    apply hω
    exact ⟨M.affinePointsTarget (l ≫ p) (CommAlgCat.of F F) x,
      DFunLike.congr_fun (rational_naturality F M (l ≫ p)) x⟩
  · rintro _ ⟨u, rfl⟩
    exact hu u

end Langlands.Global.AdelicGroupPoints
