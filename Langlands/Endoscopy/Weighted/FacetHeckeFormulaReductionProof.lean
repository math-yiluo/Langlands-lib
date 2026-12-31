import Langlands.Endoscopy.Weighted.FacetHeckeOrbit
import Langlands.Endoscopy.Weighted.FacetHeckeAverage
import Langlands.Endoscopy.Weighted.FacetHeightLawAssembly

/-! # Computing the height law from the three double cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Height

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {Y : Inherited t S W v₀ e P}

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

/-- The coefficient of the height monomial is the indicator of the character-height
fibre, including for heights outside the image of the translate. -/
private theorem fibreLaw_integral (J : Y.Parabolic T q) (A₀ : Subgroup (rationalPoints Y.C.G))
    (m : rationalPoints Y.C.G) (H : t.flat e T) :
    J.fibreLaw A₀ m H =
      (∫ k in (A₀ : Set (rationalPoints Y.C.G)),
        (AddMonoidAlgebra.single (J.heightVector (m * k)) (1 : ℝ)).coeff H
          ∂(RationalLie.groupHaar Y.base.model)) / (RationalLie.groupHaar Y.base.model).real A₀ := by
  classical
  let s := {k | J.Q.height (m * k) = J.L.eval t e H}
  have hs : IsOpen s := (J.Q.locallyConstant_height.comp_continuous
    (continuous_const.mul continuous_id)).isOpen_fiber _
  have he : (fun k => (AddMonoidAlgebra.single (J.heightVector (m * k)) (1 : ℝ)).coeff H) =
      s.indicator (fun _ => (1 : ℝ)) := by
    funext k
    have hiff : J.heightVector (m * k) = H ↔ k ∈ s := by
      rw [← J.height.1.eq_iff, J.eval_heightVector]
      rfl
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Set.indicator_apply, hiff]
  rw [he, setIntegral_indicator hs.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rfl

end Height

/-- The orbit identities, Iwahori indices and Bernstein action give the normalized
single-field formula for every allowed system of indices. -/
theorem heckeFormulaReduction : HeckeFormulaReductionStatement.{i,x,y,r,u,w} := by
  classical
  intro hOrbit hIndex hBern D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v v' c₀ N
    hN hD he h₀ hv hv' Y Z U J b τ m hm hb hc n n' n₁ n₂ n₅ l₄ hx hn H
  obtain ⟨hLK, a, b', c, d, ha, hb', hlift, ⟨y₀, hy₀, z₀, hz₀, hprod⟩, hd,
    hmove₁, hmove₂, hsub, horb⟩ :=
    hOrbit hN hD he h₀ hv hv' U J b τ m hm hb hc n n' n₁ n₂ n₅ l₄ hx hn
  let : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
  let : IsTopologicalGroup (rationalPoints Y.C.G) := rationalPoint_isTopologicalGroup F Y.C.G
  let : MeasurableSpace (rationalPoints Y.C.G) := borel _
  let : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space (rationalPoints Y.C.G) := rationalPoint_t2Space F Y.C.G
  let : LocallyCompactSpace (rationalPoints Y.C.G) := rationalPoint_locallyCompactSpace F Y.C.G
  let : SecondCountableTopology (rationalPoints Y.C.G) :=
    rationalPoint_secondCountableTopology F Y.C.G
  let dg := RationalLie.groupHaar Y.base.model
  let : dg.IsMulRightInvariant := RationalLie.haar_right Y.C.redG dg
  have hA : IsOpen (U.gradeKernel : Set (rationalPoints Y.C.G)) :=
    U.compact.isOpen.isOpenMap_subtype_val _ (U.locallyConstant_gradePerm.isOpen_fiber 1)
  have hAc : IsCompact (U.gradeKernel : Set (rationalPoints Y.C.G)) := by
    apply U.compact.isCompact.of_isClosed_subset (U.gradeKernel.isClosed_of_isOpen hA)
    rintro _ ⟨g, _, rfl⟩
    exact g.property
  let L := Y.C.alcoveFixer t c₀
  let χ (h : t.flat e T) :=
    (AddMonoidAlgebra.single h (1 : ℝ)).coeff (-t.flatHeight e T l₄ + H)
  let f (g : rationalPoints Y.C.G) := χ (J.heightVector g)
  have hf : Continuous f := (J.Q.locallyConstant_height.comp
    (fun h => χ ((LinearEquiv.ofBijective (J.L.eval t e) J.height).symm h))).continuous
  have hK (g) (z) (hz : z ∈ Y.base.model.integralPoints) : f (g * z) = f g := by
    unfold f Inherited.Parabolic.heightVector
    rw [J.Q.height_mul_of_mem_integralPoints _ hz]
  have h₁ : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (i * (a * x)) = f (a * (j * x)) := by
    intro i hi
    obtain ⟨j, hj, hjx⟩ := hmove₁ i hi
    exact ⟨j, hj, fun x => congrArg χ (hjx x)⟩
  have h₂ : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (a * (i * (b' * x))) = f (a * (b' * (j * x))) := by
    intro i hi
    obtain ⟨j, hj, hjx⟩ := hmove₂ i hi
    exact ⟨j, hj, fun x => congrArg χ (hjx x)⟩
  have htest (k : rationalPoints Y.C.G) :
      (AddMonoidAlgebra.single (J.heightVector (m * k)) (1 : ℝ)).coeff H =
        f (a * (y₀ * (b' * (z₀ * (c * k))))) := by
    simp only [hprod, mul_assoc, hd, f, χ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      eq_neg_add_iff_add_eq]
  have hidx := hIndex hN hD he h₀ hc.1 hc.2.1 Y
  have h := HeckeAverage.triple dg hA hAc Y.base.model.isCompact_integralPoints_localField
    hLK a b' c (hidx n₅ a ha) (hidx (n₂⁻¹ * n' * n₁) b' hb') (hidx n₁⁻¹ c hlift)
    f hf hK h₁ h₂ hsub horb hy₀ hz₀
  obtain ⟨Ψ, _, _, hact, hsph, heval, _⟩ := hBern hN hD he h₀ hc J dg
  rw [fibreLaw_integral]
  simp_rw [htest]
  refine h.trans ?_
  have hmul : ∀ x y z : t.Hecke v₀ c₀ (t.Heights e T), x * y * z = x * (y * z) := mul_assoc
  have hgroup : ∀ x y z : rationalPoints Y.C.G, x * y * z = x * (y * z) := mul_assoc
  simp only [Transport.formula, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← heval, hmul, hgroup,
    hact n₅ a ha, hact (n₂⁻¹ * n' * n₁) b' hb', hact n₁⁻¹ c hlift, hsph, f, χ]

end Langlands.Endoscopy.Weighted.Facet
