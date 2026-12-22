import Langlands.Stabilization.Elliptic.FirstObstructionDerived
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Points of a reductive group as products of torus and derived-group points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

/-- A homomorphism of commutative group schemes over a field into a split torus that is
surjective on cocharacters has a section. -/
theorem IsSplitTorus.exists_section_of_surjective_cocharacter {L : Type u} [Field L]
    {A C : CommGroupScheme (Spec (CommRingCat.of L))} (hC : IsSplitTorus C.toGrp) (f : A ⟶ C)
    (hf : Function.Surjective (fun ν : cocharacterLattice A => ν ≫ f)) :
    ∃ s : C ⟶ A, s ≫ f = 𝟙 C := by
  obtain ⟨hfree, -⟩ := hC.free_finite_cocharacterLattice
  let φ : cocharacterLattice A →+ cocharacterLattice C :=
    { toFun := fun ν => ν ≫ f
      map_zero' := by simp
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property φ.toIntLinearMap LinearMap.id hf
  obtain ⟨s, hs⟩ := hC.exists_hom_of_cocharacterMap g
  refine ⟨s, hC.hom_ext_of_cocharacters_over_field fun ν => ?_⟩
  rw [← Category.assoc, hs, Category.comp_id]
  exact LinearMap.congr_fun hg ν

/-- Let `M` be a connected reductive group over a field `k`, with derived subgroup `d` and a
maximal torus `i`, split over the extension `L`. On every test scheme over `Spec L`, every point
of `M` is the product of a point of the torus and a point of the derived subgroup. -/
theorem exists_torus_mul_derived {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {M D : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ M} {i : T.toGrp ⟶ M} (hM : IsConnectedReductive M) (hd : IsDerivedSubgroup d)
    (hi : IsMaximalTorus i) (hT : IsSplitTorus (GaloisPointComparison.baseChanged k L T.toGrp))
    {Z : Over (Spec (CommRingCat.of k))}
    (a : Z ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L))) (x : Z ⟶ M.X) :
    ∃ (t : Z ⟶ T.toGrp.X) (y : Z ⟶ D.X), (t ≫ i.hom.hom) * (y ≫ d.hom.hom) = x := by
  obtain ⟨D', q, -, hq, -, hcoch⟩ := cocenterQuotientExistence k M D d hM hd
  obtain ⟨hD', hsurj⟩ := hcoch T i hi L hT
  let b := GaloisPointComparison.baseMap k L
  obtain ⟨s, hs⟩ := IsSplitTorus.exists_section_of_surjective_cocharacter hD'
    ((CommGroupScheme.baseChange b).map (Additive.ofMul (i ≫ q) : T ⟶ D')) hsurj
  let ZL : Over (Spec (CommRingCat.of L)) := Over.mk a.left
  let e := LocalGroupIso.overBaseIso a
  let p := (baseChangePointsEquiv b D'.toGrp ZL).symm (e.inv ≫ x ≫ q.hom.hom)
  let t := e.hom ≫ baseChangePointsEquiv b T.toGrp ZL (p ≫ s.toMul.hom.hom)
  have ht : t ≫ i.hom.hom ≫ q.hom.hom = x ≫ q.hom.hom := by
    have h1 := baseChangePointsEquiv_comp b (i ≫ q) ZL (p ≫ s.toMul.hom.hom)
    have h2 : (p ≫ s.toMul.hom.hom) ≫ ((Over.pullback b).mapGrp.map (i ≫ q)).hom.hom = p := by
      rw [Category.assoc]
      exact (congrArg (fun f => p ≫ (Additive.toMul f).hom.hom) hs).trans (Category.comp_id p)
    rw [h2, MulEquiv.apply_symm_apply] at h1
    simp only [t, Category.assoc]
    rw [← Grp.comp_hom_hom, ← h1, Iso.hom_inv_id_assoc]
  have hk : (t ≫ i.hom.hom)⁻¹ * x ∈ (SubgroupFunctor.range (kernelι q)).carrier Z := by
    rw [mem_range_kernelι_iff, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ht,
      inv_mul_cancel]
  rw [hq.2.2.2, SubgroupFunctor.mem_range] at hk
  obtain ⟨y, hy⟩ := hk
  exact ⟨t, y, by rw [hy, mul_inv_cancel_left]⟩

end Langlands.GroupScheme

namespace Langlands.Stabilization.Elliptic.RegularDatum

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F

/-- The maximal torus of `G₀` splits over `F̄`. -/
theorem isSplitTorus_torus :
    IsSplitTorus (GaloisPointComparison.baseChanged F K r.a.torus.toGrp) :=
  IsTorus.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
    (IsTorus.baseChange_of_isAlgebraic F K _ r.a.isMaximal.1)

/-- On every test scheme over `F̄`, every point of `G₀` is the product of a point of the
maximal torus and a point of the derived group. -/
theorem exists_torus_mul_derived {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) (x : Z ⟶ r.G₀.X) :
    ∃ (t : Z ⟶ r.a.torus.toGrp.X) (y : Z ⟶ r.a.derived.X),
      (t ≫ r.a.inclusion.hom.hom) * (y ≫ r.a.derivedInclusion.hom.hom) = x :=
  GroupScheme.exists_torus_mul_derived K r.a.isCover.isConnectedReductive
    r.a.isCover.isDerivedSubgroup r.a.isMaximal r.isSplitTorus_torus a x

end Langlands.Stabilization.Elliptic.RegularDatum
