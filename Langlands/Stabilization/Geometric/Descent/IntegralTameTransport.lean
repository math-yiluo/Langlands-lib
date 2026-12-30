import Langlands.Stabilization.Geometric.Descent.TameCentralizer
import Langlands.Stabilization.Geometric.Descent.CentralUnits
import Langlands.Stabilization.Singular.TameTransportProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.IntegralModel.MaximalCompact
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.SimplyConnected.LocalQuotientSurjectivity

/-! # Integral conjugators for the inverse image of a neutral centralizer -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
universe u

namespace Langlands.Stabilization.Geometric.Descent
open GroupScheme GaloisPointComparison CharZeroLocalField Endoscopy.Weighted

variable {F : Type u} [Field F] [CharZero F] {D G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

omit [CharZero F] in
private theorem central_discrepancy (h : CentralQuotient i q) {a b : rationalPoints G}
    (he : rationalPoints.map q b = rationalPoints.map q a) :
    a * b⁻¹ ∈ Subgroup.center (rationalPoints G) := by
  have hz : a * b⁻¹ ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) := by
    rw [← h.quotient.2.2.2, mem_range_kernelι_iff]
    change rationalPoints.map q (a * b⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  obtain ⟨z, he'⟩ := SubgroupFunctor.mem_range.mp hz
  rw [← he']
  exact Subgroup.mem_center_iff.mpr fun x => (commute_of_mem_center (h.central _ z) x).eq.symm

omit [CharZero F] in
private theorem fixed_inner_eq (s : rationalPoints G) :
    endomorphismFixedSubgroup (G.innerAut s).asIso.hom = G.pointCentralizer s := by
  ext T x
  rw [mem_pointCentralizer]
  change x ≫ (G.innerIso s).hom.hom.hom = x ↔ _
  have he : G.constantPoint s T = toUnit T ≫ s := by
    unfold constantPoint
    congr 1
  rw [comp_innerIso_hom, he, mul_inv_eq_iff_eq_mul, eq_comm]

set_option maxHeartbeats 600000 in
private theorem tame_reductive (hG : IsConnectedReductive G) (s : rationalPoints G)
    (m : ℕ) (hm : 0 < m) (hp : (G.innerAut s) ^ m = 1)
    (j : D ⟶ G) (hj : IsClosedSubgroup j)
    (hr : SubgroupFunctor.range j = SubgroupFunctor.range (neutralι hG s)) :
    IsConnectedFixed (G.innerAut s) j ∧ IsConnectedReductive D := by
  let C := fullCentralizer hG s
  have hrep : (endomorphismFixedSubgroup (G.innerAut s).asIso.hom).IsRepresentedBy C.hom := by
    rw [fixed_inner_eq]
    exact C.represents
  have hc := (Singular.neutral_iff_range hrep hj).mpr hr
  obtain ⟨_, hred⟩ := finiteOrderFixedReductive F G hG _ m (Nat.cast_ne_zero.mpr hm.ne') hp
    C.group C.hom hrep C.closed
  have h1 : (SubgroupFunctor.range (neutralι hG s)).IsRepresentedBy j := ⟨hj.mono_overHom, hr⟩
  have h2 : (SubgroupFunctor.range (neutralι hG s)).IsRepresentedBy (neutralι hG s) :=
    ⟨(neutralι_closed hG s).mono_overHom, rfl⟩
  exact ⟨hc, IsConnectedReductive.of_iso (h1.isoOfIsRepresentedBy h2) hred⟩

private abbrev geom (G : GroupScheme (Spec (CommRingCat.of F))) :=
  (GaloisPoint.extend F (SeparableClosure F) G).comp (rationalCoeffEquiv F G).toMonoidHom

omit [CharZero F] in
private theorem geom_map (j : D ⟶ G) (x : rationalPoints D) :
    geom G (rationalPoints.map j x) = D.affinePointsTarget j (CommAlgCat.of F (SeparableClosure F))
      (geom D x) := by
  simp only [geom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rationalCoeffEquiv_map,
    LocalQuotientSurjectivity.affinePointsTarget_extend]

/-- A geometric factor through a closed immersion descends if its image is rational. -/
private theorem descend_factor [IsAffine D.X.left] [IsAffine G.X.left]
    (j : D ⟶ G) (hj : IsClosedSubgroup j) (x : rationalPoints G)
    (d : D.affinePoints (CommAlgCat.of F (SeparableClosure F)))
    (he : geom G x = D.affinePointsTarget j (CommAlgCat.of F (SeparableClosure F)) d) :
    ∃ a : rationalPoints D, x = rationalPoints.map j a := by
  let A := CommAlgCat.of F (SeparableClosure F)
  have hfix : d ∈ GaloisPoint.fixedSubgroup F (SeparableClosure F) D := by
    intro σ
    have : Mono j.hom.hom := hj.mono_overHom
    apply (cancel_mono j.hom.hom).mp
    change D.affinePointsTarget j A (GaloisPoint.conjugate F (SeparableClosure F) D σ d) =
      D.affinePointsTarget j A d
    rw [LocalQuotientSurjectivity.affinePointsTarget_conjugate, ← he]
    exact GaloisPoint.conjugate_extend F (SeparableClosure F) G σ _
  obtain ⟨y, hy⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) D d).mpr hfix
  refine ⟨(rationalCoeffEquiv F D).symm y, ?_⟩
  have hinj : Function.Injective (geom G) :=
    (GaloisPoint.extend_injective F (SeparableClosure F) G).comp (rationalCoeffEquiv F G).injective
  apply hinj
  rw [geom_map, he]
  simp only [geom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, hy]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 600000 in
omit [CharZero F] in
/-- A bounded conjugate is integral if its image in the central quotient is the image
of an integral point. -/
private theorem integral_of_quotient (h : CentralQuotient i q) (M : LocalFieldIntegralModel F G)
    (hM : IsReductive M.group) {g : rationalPoints G} (hg : g ∈ M.integralPoints)
    (a : rationalPoints G)
    (ha : rationalPoints.map q (a⁻¹ * g * a) ∈ M.integralPoints.map (rationalPoints.map q)) :
    a⁻¹ * g * a ∈ M.integralPoints := by
  have := h.source.isAffineHom
  have := h.source.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨hK, hmax⟩ := IntegralModel.maximalCompactStatement F G h.source M
    (hM.isConnectedReductive_algebraMap 𝓀[F])
  obtain ⟨b, hb, he⟩ := Subgroup.mem_map.mp ha
  have hz := central_discrepancy h he
  let x := a⁻¹ * g * a
  have hc : Commute x b⁻¹ := by
    have h0 : b⁻¹ * (x * b⁻¹) = x * b⁻¹ * b⁻¹ := Subgroup.mem_center_iff.mp hz _
    rw [← mul_assoc] at h0
    exact (mul_right_cancel h0).symm
  let U := M.integralPoints.map (MulAut.conj a⁻¹).toMonoidHom
  have hu : IsCompact (U : Set (rationalPoints G)) :=
    hK.image (show Continuous (fun y => a⁻¹ * y * (a⁻¹)⁻¹) by fun_prop)
  have hx : x ∈ U := ⟨g, hg, by simp [x]⟩
  obtain ⟨_, hw, hxw⟩ := compact_subgroup_mul hc hu hK hx (M.integralPoints.inv_mem hb)
  have hk := mem_maximalCompact_of_central hz hw hxw hK hmax
  simpa only [inv_mul_cancel_right] using M.integralPoints.mul_mem hk hb

set_option maxHeartbeats 900000 in
private theorem integral_inner_transport (hG : IsConnectedReductive G)
    (M : LocalFieldIntegralModel F G) (hM : IsReductive M.group)
    {s : rationalPoints G} (hs : s ∈ M.integralPoints) (m : ℕ) (hm : 0 < m)
    (hp : (residueChar F).Coprime m) (hsm : s ^ m = 1)
    (j : D ⟶ G) (hj : IsClosedSubgroup j)
    (hr : SubgroupFunctor.range j = SubgroupFunctor.range (neutralι hG s)) :
    (∃ N : LocalFieldIntegralModel F D, IsReductive N.group ∧
      N.integralPoints = M.integralPoints.comap (rationalPoints.map j)) ∧
    ∀ a : rationalPoints G, a⁻¹ * s * a ∈ M.integralPoints →
      ∃ d : rationalPoints D, ∃ c ∈ M.integralPoints, a = rationalPoints.map j d * c := by
  have hα : (G.innerAut s) ^ m = 1 := by rw [← map_pow, hsm, map_one]
  obtain ⟨hi, hD⟩ := tame_reductive hG s m hm hα j hj hr
  have hext : ∃ e : M.Hom M (G.innerAut s).asIso.hom, IsIso e.hom := by
    obtain ⟨v, rfl⟩ := hs
    change ∃ e : M.Hom M (G.innerIso (M.integralPointMap v)).hom, IsIso e.hom
    refine ⟨⟨(M.group.innerIso v).hom, ?_⟩, ?_⟩
    · rw [baseChange_innerIso_hom, innerIso_hom_comp]
      rfl
    · exact inferInstanceAs (IsIso (M.group.innerIso v).hom)
  obtain ⟨⟨N, _, hN, _, hNK, _⟩, htrans⟩ := Singular.tameTransport F G hG M hM _ m hm hp hα
    hext D j hi hD hj
  refine ⟨⟨N, hN, hNK⟩, ?_⟩
  intro a ha
  have := hG.isAffineHom
  have := hD.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let A := CommAlgCat.of F (SeparableClosure F)
  have hδ : (geom G a)⁻¹ * G.affinePointsTarget (G.innerIso s).hom A (geom G a) ∈
      unramifiedUnit M := by
    rw [← geom_map, ← map_inv, ← map_mul]
    obtain ⟨_, he⟩ := unramifiedUnitLang F
    change a⁻¹ * rationalPoints.map (G.innerIso s).hom a ∈ (unramifiedUnit M).comap (geom G)
    rw [← (he G hG M hM).1, rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
    exact M.integralPoints.mul_mem ha (M.integralPoints.inv_mem hs)
  have hstable : ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      (σ • geom G a) * (geom G a)⁻¹ ∈ (D.affinePointsTarget j A).range := by
    intro σ
    have hσ : σ • geom G a = geom G a := GaloisPoint.conjugate_extend F (SeparableClosure F) G σ _
    rw [hσ, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨d, c, hc, he⟩ := (htrans (geom G a) hδ).mp hstable
  have hfac : geom G (a * c⁻¹) = D.affinePointsTarget j A d := by
    rw [map_mul, map_inv, he, mul_inv_cancel_right]
  obtain ⟨d', hd'⟩ := descend_factor j hj _ _ hfac
  exact ⟨d', c, hc, mul_inv_eq_iff_eq_mul.mp hd'⟩

set_option maxHeartbeats 900000 in
/-- Local transport in coordinates in which the element has an integral lift. -/
theorem integral_descendant_transport (h : CentralQuotient i q) (M : LocalFieldIntegralModel F G)
    (hM : IsReductive M.group) {g : rationalPoints G} (hg : g ∈ M.integralPoints)
    (hss : SemisimplePoint.IsSemisimple (rationalPoints.map q g))
    (hd : ValuativeRel.valuation F (weylDiscriminant h.target (rationalPoints.map q g)) = 1)
    (j : D ⟶ G) (hj : IsClosedSubgroup j)
    (hr : SubgroupFunctor.range j = SubgroupFunctor.range (descendantι h.target (rationalPoints.map q g) q)) :
    (∃ N : LocalFieldIntegralModel F D, IsReductive N.group ∧
      N.integralPoints = M.integralPoints.comap (rationalPoints.map j)) ∧
    ∀ a : rationalPoints G, rationalPoints.map q (a⁻¹ * g * a) ∈
      M.integralPoints.map (rationalPoints.map q) →
      ∃ d : rationalPoints D, ∃ c ∈ M.integralPoints, a = rationalPoints.map j d * c := by
  have := h.source.isAffineHom
  have := h.source.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let := LocalGalois.localNormedField F
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  obtain ⟨s, hs, u, _, hJ, _⟩ := Singular.integralJordan F G M g hg
  obtain ⟨m, hm, hp, hsm⟩ := hJ.2.2.1
  have hcent := hr.trans (descendant_tame_part h M hg hss hd hJ)
  obtain ⟨hmodel, htransport⟩ := integral_inner_transport h.source M hM hs m hm hp hsm j hj hcent
  refine ⟨hmodel, fun a ha => htransport a ?_⟩
  have hparts := Singular.conjugate_mem_iff_parts hJ (residueChar_prime F).pos M.integralPoints
    M.isCompact_integralPoints_localField.isClosed a
  exact (hparts.mp (integral_of_quotient h M hM hg a ha)).1

end Langlands.Stabilization.Geometric.Descent
