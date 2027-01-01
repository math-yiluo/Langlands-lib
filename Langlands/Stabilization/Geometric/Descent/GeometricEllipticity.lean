import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.CentralIsogeny.FpqcReflectionHelpers

/-! # Ellipticity under geometric conjugacy for connected full centralizers -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Elliptic.StrongDescent

namespace GeometricEllipticity

section Transport

variable {S : Scheme.{u}} {G I T : GroupScheme S} {x y : 𝟙_ (Over S) ⟶ G.X} {i : I ⟶ G}

/-- Two transporters differ by an element of the centralizer. They therefore
agree on the image of every central map into that centralizer. -/
theorem transport_unique (hi : (G.pointCentralizer x).IsRepresentedBy i)
    {ν : T ⟶ I} (hν : IsCentral ν) (g g' : 𝟙_ (Over S) ⟶ G.X)
    (hg : g * x * g⁻¹ = y) (hg' : g' * x * g'⁻¹ = y) :
    (ν ≫ i) ≫ (G.innerIso g').hom = (ν ≫ i) ≫ (G.innerIso g).hom := by
  have hc : (g⁻¹ * g') * x = x * (g⁻¹ * g') := by
    calc (g⁻¹ * g') * x = g⁻¹ * (g' * x * g'⁻¹) * g' := by group
      _ = g⁻¹ * (g * x * g⁻¹) * g' := by rw [hg, hg']
      _ = x * (g⁻¹ * g') := by group
  have hmem : g⁻¹ * g' ∈ (SubgroupFunctor.range i).carrier (𝟙_ (Over S)) := by
    rw [hi.2, mem_pointCentralizer, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
    exact hc
  obtain ⟨τ, hτ⟩ := SubgroupFunctor.mem_range.mp hmem
  have he : g' = g * (τ ≫ i.hom.hom) := by rw [hτ]; group
  rw [he, innerIso_mul_hom, ← Category.assoc, Category.assoc ν i,
    ← innerIso_hom_comp, ← Category.assoc, hν.comp_innerIso_hom]

end Transport

variable {F : Type u} [Field F] [CharZero F]
    {G I J T : GroupScheme (Spec (CommRingCat.of F))} {x y : rationalPoints G}
    {i : I ⟶ G} {j : J ⟶ G}

local notation "K" => AlgebraicClosure F
local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange (b)

omit [CharZero F] in
theorem restrict_section (x : rationalPoints G) :
    (baseChangeBasePointsEquiv (b) G).symm (toUnit (Over.mk (b)) ≫ x) =
      baseChangeSectionHom (b) G x := by
  apply (baseChangeBasePointsEquiv (b) G).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  rfl

omit [CharZero F] in
theorem represents (hi : (G.pointCentralizer x).IsRepresentedBy i) :
    (((B).obj G).pointCentralizer (baseChangeSectionHom (b) G x)).IsRepresentedBy
      ((B).map i) := by
  have h := hi.baseChange (b)
  rw [pointCentralizer_baseChange] at h
  change (((B).obj G).pointCentralizer
    ((baseChangeBasePointsEquiv (b) G).symm (toUnit (Over.mk (b)) ≫ x))).IsRepresentedBy _ at h
  rwa [restrict_section] at h

/-- Central maps to the first centralizer can be transported to the second
over the ground field even though the transporter itself is geometric. -/
theorem exists_transport [IsAffineHom T.X.hom] [IsAffineHom J.X.hom]
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    (hj : (G.pointCentralizer y).IsRepresentedBy j)
    {ν : T ⟶ I} (hν : IsCentral ν) (g : rationalPoints ((B).obj G))
    (hg : g * baseChangeSectionHom (b) G x * g⁻¹ = baseChangeSectionHom (b) G y) :
    ∃ ν' : T ⟶ J, IsCentral ν' ∧ (B).map (ν' ≫ j) =
      (B).map (ν ≫ i) ≫ (((B).obj G).innerIso g).hom := by
  have hp := isRepresentedBy_pointCentralizer_comp_iso (represents hi) (((B).obj G).innerIso g)
  erw [comp_innerIso_hom, constantPoint_self, hg] at hp
  let e := hp.isoOfIsRepresentedBy (represents hj)
  let f := (B).map ν ≫ e.hom
  have he : f ≫ (B).map j = (B).map (ν ≫ i) ≫ (((B).obj G).innerIso g).hom := by
    unfold f e
    rw [Category.assoc, SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp,
      Functor.map_comp, Category.assoc]
  have : Mono ((B).map j).hom.hom := (represents hj).1
  have hcompat (σ : K ≃ₐ[F] K) :
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map f ≫
        (descentBaseChangeIso (b) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) J).hom =
      (descentBaseChangeIso (b) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) T).hom ≫ f := by
    apply cancel_mono_hom ((B).map j)
    have hg' := descentBasePoint_conj (b) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G x y g hg
    have ht := transport_unique (represents hi) (hν.baseChange (b)) _ _ hg hg'
    rw [← Functor.map_comp] at ht
    rw [Category.assoc, ← descentBaseChangeIso_naturality, ← Category.assoc,
      ← Functor.map_comp, he, descent_conjugate_inclusion,
      descentBaseChangeIso_naturality, Category.assoc, Category.assoc, he, ht]
  obtain ⟨ν', hν'⟩ := GroupScheme.Descent.GaloisHom.exists_hom f hcompat
  refine ⟨ν', IsCentral.of_baseChange (b) ?_, by rw [Functor.map_comp, hν', he]⟩
  rw [hν']
  exact (hν.baseChange (b)).comp_iso e

theorem elliptic_of_conj (hG : IsConnectedReductive G)
    (hx : IsConnectedReductive (fullCentralizer hG x).group)
    (hy : IsConnectedReductive (fullCentralizer hG y).group)
    (h : IsConj (baseChangeSectionHom (b) G x) (baseChangeSectionHom (b) G y))
    (hell : IsElliptic hG y) : IsElliptic hG x := by
  intro ν hν
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let := hG.isAffineHom
  let := (neutralι_closed hG y).isAffineHom
  let : IsAffineHom (Gm (Spec (CommRingCat.of F))).toGrp.X.hom := isSplitTorus_gm.isAffineHom
  obtain ⟨ν', hc, ht⟩ := exists_transport (ConnectedCentralizer.neutral_represents hG x hx)
    (ConnectedCentralizer.neutral_represents hG y hy) hν g hg
  have hh := ((hell ν' hc).baseChange (b)).comp_iso (((B).obj G).innerIso g).symm
  rw [ht, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at hh
  exact IsCentral.of_baseChange (b) hh

/-- The split-centre test agrees for geometrically conjugate sections whose
full centralizers are connected reductive. -/
theorem elliptic_iff (hG : IsConnectedReductive G)
    (hx : IsConnectedReductive (fullCentralizer hG x).group)
    (hy : IsConnectedReductive (fullCentralizer hG y).group)
    (h : IsConj (toUnit (Over.mk (b)) ≫ x) (toUnit (Over.mk (b)) ≫ y)) :
    IsElliptic hG x ↔ IsElliptic hG y := by
  have hh := (baseChangeBasePointsEquiv (b) G).symm.toMonoidHom.map_isConj h
  simp only [MulEquiv.coe_toMonoidHom, restrict_section] at hh
  exact ⟨elliptic_of_conj hG hy hx hh.symm, elliptic_of_conj hG hx hy hh⟩

end GeometricEllipticity


end Langlands.Stabilization.Geometric.Descent
