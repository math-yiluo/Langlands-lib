import Langlands.Stabilization.Spectral.AdelicTestTypes
import Langlands.TraceFormula.AdelicFiniteSchwartzTensor

/-! # Cyclic representations of compact translates and convolution -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula TraceFormula.TwistedDiscrete
  Automorphic.GroupSchemeFunctions

section Orbit

variable {C X : Type} [Group C]
  (ρ : Representation ℂ C (X → ℂ)) (f : X → ℂ)

private def OrbitImage (g : X → ℂ) : Prop :=
  ∃ L : Module.End ℂ (X → ℂ), ∀ k : C, L (ρ k f) = ρ k g

private theorem orbit_self : OrbitImage ρ f f := ⟨LinearMap.id, fun _ => rfl⟩

private theorem orbit_trans {g h : X → ℂ} (hg : OrbitImage ρ f g) (hh : OrbitImage ρ g h) :
    OrbitImage ρ f h := by
  obtain ⟨L, hL⟩ := hg
  obtain ⟨M, hM⟩ := hh
  exact ⟨M.comp L, fun k => by rw [LinearMap.comp_apply, hL, hM]⟩

private theorem type_of_orbit [TopologicalSpace C] [IsTopologicalGroup C]
    (hc : Continuous fun k => ρ k f)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => ρ k f))) :
    ∃ T : CompactTypeData C, ∀ g, OrbitImage ρ f g → g ∈ T.span ρ := by
  let W := Submodule.span ℂ (Set.range fun k => ρ k f)
  have hW (k : C) : W ≤ W.comap (ρ k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨k * j, by simp only [map_mul, Module.End.mul_apply]⟩
  let σ := ρ.subrepresentation W hW
  let : FiniteDimensional ℂ W := hfin
  let e := (Module.finBasis ℂ W).equivFun
  let τ := (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp σ
  have ht (k : C) (v) : τ k v = e (σ k (e.symm v)) := rfl
  have hs (w : W) : Continuous fun k => σ k w := by
    apply continuous_induced_rng.mpr
    change Continuous fun k => ρ k w.val
    suffices ∀ x ∈ W, Continuous fun k => ρ k x from this w w.property
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj : Continuous fun k => ρ (k * j) f :=
        hc.comp (continuous_id.mul (continuous_const (y := j)))
      simpa only [map_mul, Module.End.mul_apply] using hj
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a
  let T : CompactTypeData C := ⟨Module.finrank ℂ W, τ, fun v =>
    e.toLinearMap.continuous_of_finiteDimensional.comp (hs (e.symm v))⟩
  refine ⟨T, ?_⟩
  rintro g ⟨L, hL⟩
  let M := L.comp (W.subtype.comp e.symm.toLinearMap)
  have hM (k : C) : M.comp (τ k) = (ρ k).comp M := by
    apply LinearMap.ext
    intro v
    change L (e.symm (τ k v)).val = ρ k (L (e.symm v).val)
    rw [ht, e.symm_apply_apply]
    change L (ρ k (e.symm v).val) = _
    suffices ∀ x ∈ W, L (ρ k x) = ρ k (L x) from this _ (e.symm v).property
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      change L (ρ k (ρ j f)) = ρ k (L (ρ j f))
      rw [hL]
      simpa only [map_mul, Module.End.mul_apply] using hL (k * j)
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx => simp only [map_smul, hx]
  let P : T.representation.IntertwiningMap ρ := ⟨M, hM⟩
  let w : W := ⟨ρ 1 f, Submodule.subset_span ⟨1, rfl⟩⟩
  refine Submodule.mem_iSup_of_mem P ⟨e w, ?_⟩
  change L (e.symm (e w)).val = g
  rw [e.symm_apply_apply]
  exact (hL 1).trans (by rw [map_one]; rfl)

end Orbit

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

theorem AdelicLevels.compact_outside (K : AdelicLevels F G) (V : Finset (FinitePlace F)) :
    IsCompact (CanonicalSelectedTrace.outside (G := G) K.L V : Set A) := by
  rw [← K.away_eq]
  exact (K.away V).isCompact.image continuous_subtype_val

private theorem full_finite_projection (K : AdelicLevels F G)
    [LocallyOfFiniteType G.X.hom] (D : AdelicTwist F G) (x : K.full D) :
    finite F G x.val ∈ finite F G '' (CanonicalSelectedTrace.outside (G := G) K.L ∅ : Set A) := by
  refine ⟨ofFinite F G (finite F G x.val), ⟨infinite_ofFinite _ _ _, ?_, ?_⟩,
    finite_ofFinite _ _ _⟩
  · simp
  · intro p _
    rw [← finiteTensorProjection_finite, finite_ofFinite, finiteTensorProjection_finite]
    exact (iInf_le (fun q => (K.L q).toSubgroup.comap
      (atPlace F G (.inr q)).toMonoidHom) p) x.property.2

variable [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

open TestTypes

private theorem full_right_finite (K : AdelicLevels F G)
    {f : A → ℂ} (hs : IsAdelicTestFunction F G f)
    (hf : IsInfiniteSubgroupFiniteFunction F G D.K f) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k => rightAction (K.full D).subtype k f)) := by
  classical
  obtain ⟨L, ho, hl⟩ := hs.1.2.2
  obtain ⟨B, hb⟩ := exists_finset_mem_leftCoset ⟨L, ho⟩
    ((K.compact_outside ∅).image (finite F G).continuous)
  let W := Submodule.span ℂ (Set.range fun k : D.K => fun x : A => f (x * ofInfinite F G k.val))
  let : FiniteDimensional ℂ W := hf
  let M (b : B) := LinearMap.funLeft ℂ ℂ (fun x : A => x * ofFinite F G b.val)
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ b : B, W.map (M b))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨b, hB, hu⟩ := hb _ (full_finite_projection K D k)
  let a : D.K := ⟨infinite F G k.val, k.property.1⟩
  let u := b⁻¹ * finite F G k.val
  have he : ofFinite F G b * ofInfinite F G a.val * ofFinite F G u = k.val := by
    rw [(factors_commute F G a.val b).eq.symm, mul_assoc, ← map_mul]
    change ofInfinite F G (infinite F G k.val) *
      ofFinite F G (b * (b⁻¹ * finite F G k.val)) = _
    rw [mul_inv_cancel_left, ofInfinite_eq_pair, ofFinite_eq_pair,
      AdelicGroupPoints.pair_mul, mul_one, one_mul, pair_projections]
  refine Submodule.mem_iSup_of_mem (⟨b, hB⟩ : B)
    ⟨fun x => f (x * ofInfinite F G a.val), Submodule.subset_span ⟨a, rfl⟩, ?_⟩
  funext x
  change f (x * ofFinite F G b * ofInfinite F G a.val) = f (x * k.val)
  rw [← he, ← mul_assoc, ← mul_assoc]
  exact (hl _ hu _).symm

section Translations

variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  (j : C →* AdelicGroupPoints F G) (hj : Continuous j)

local notation "L" => leftAction j
local notation "R" => rightAction j

include hj in
private theorem left_type (h : D.Test)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k => R k (fun x => h.val x⁻¹)))) :
    ∃ T : CompactTypeData C, ∀ g, OrbitImage L h.val g → g ∈ T.span L := by
  apply type_of_orbit
  · apply continuous_pi
    intro x
    exact h.property.1.1.1.comp (hj.inv.mul continuous_const)
  · let W := Submodule.span ℂ (Set.range fun k => R k (fun x => h.val x⁻¹))
    let : FiniteDimensional ℂ W := hf
    let M := LinearMap.funLeft ℂ ℂ (fun x : A => x⁻¹)
    refine Submodule.finiteDimensional_of_le (S₂ := W.map M) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext x
    change h.val (x⁻¹ * j k)⁻¹ = h.val ((j k)⁻¹ * x)
    rw [mul_inv_rev, inv_inv]

include hj in
private theorem right_type (h : D.Test)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => R k h.val))) :
    ∃ T : CompactTypeData C, ∀ g, OrbitImage R h.val g → g ∈ T.span R := by
  refine type_of_orbit _ _ ?_ hf
  apply continuous_pi
  intro x
  exact h.property.1.1.1.comp (continuous_const.mul hj)

private theorem extend_continuous_action {X : Type} [TopologicalSpace X]
    (P : Module.End ℂ C(X, ℂ)) :
    ∃ M : Module.End ℂ (X → ℂ), ∀ f : C(X, ℂ), M f = P f := by
  let i : C(X, ℂ) →ₗ[ℂ] X → ℂ := ContinuousMap.coeFnLinearMap ℂ
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ h => ContinuousMap.ext (congrFun h))
  refine ⟨i.comp (P.comp p), fun f => ?_⟩
  change i (P ((p.comp i) f)) = i (P f)
  rw [hp]
  rfl

local notation "conv" => Hecke.convolutionIntegral (Measure.haar : Measure (AdelicGroupPoints F G))

omit [TopologicalSpace C] [IsTopologicalGroup C] in
private theorem left_image {h k : A → ℂ} (hh : Continuous h)
    (hk : IsAdelicTestFunction F G k) (D : AdelicTwist F G) :
    OrbitImage L h (conv h k) := by
  obtain ⟨M, hM⟩ := extend_continuous_action
    (rightConvolutionEnd D.smooth (isAdelicTestFunction_comp_inv D.smooth hk))
  refine ⟨M, fun t => ?_⟩
  let f : C(A, ℂ) := ⟨fun x => h ((j t)⁻¹ * x), hh.comp (continuous_const.mul continuous_id)⟩
  change M f = _
  rw [hM, convolutionIntegral_eq_rightConvolution]
  funext x
  change rightConvolution F G (fun y => k y⁻¹) f x =
    rightConvolution F G (fun y => k y⁻¹) h ((j t)⁻¹ * x)
  simp only [f, rightConvolution, ContinuousMap.coe_mk, mul_assoc]

omit [TopologicalSpace C] [IsTopologicalGroup C] in
private theorem right_image {h k : A → ℂ} (hh : IsAdelicTestFunction F G h)
    (hk : Continuous k) (D : AdelicTwist F G) :
    OrbitImage R k (conv h k) := by
  let invOp : Module.End ℂ C(A, ℂ) :=
    { toFun := fun f => ⟨fun x => f x⁻¹, f.continuous.comp continuous_inv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨M, hM⟩ := extend_continuous_action
    (invOp.comp ((rightConvolutionEnd D.smooth hh).comp invOp))
  refine ⟨M, fun t => ?_⟩
  let f : C(A, ℂ) := ⟨fun x => k (x * j t), hk.comp (continuous_id.mul continuous_const)⟩
  change M f = _
  rw [hM]
  funext x
  change rightConvolution F G h (fun y => k (y⁻¹ * j t)) x⁻¹ = conv h k (x * j t)
  simp only [rightConvolution, Hecke.convolutionIntegral, mul_inv_rev, inv_inv, mul_assoc]

end Translations

theorem adelicTestTypes : AdelicTestTypesStatement := by
  intro F _ _ G _ _ D K
  have hc : Continuous D.infiniteCompact :=
    (ofInfinite F G).continuous.comp continuous_subtype_val
  have hl (h : D.Test) := left_type (K.full D).subtype continuous_subtype_val h
    (full_right_finite (D := D) K (isAdelicTestFunction_comp_inv D.smooth h.property.1)
      h.property.2.2)
  have hr (k : D.Test) := right_type (K.full D).subtype continuous_subtype_val k
    (full_right_finite (D := D) K k.property.1 k.property.2.1)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨T, ht⟩ := left_type D.infiniteCompact hc h h.property.2.2
    obtain ⟨U, hu⟩ := right_type D.infiniteCompact hc h h.property.2.1
    exact ⟨⟨T, U⟩, ht _ (orbit_self _ _), hu _ (orbit_self _ _)⟩
  · intro h
    obtain ⟨T, ht⟩ := hl h
    obtain ⟨U, hu⟩ := hr h
    exact ⟨⟨T, U⟩, ht _ (orbit_self _ _), hu _ (orbit_self _ _)⟩
  · intro h k
    obtain ⟨T, ht⟩ := hl h
    obtain ⟨U, hu⟩ := hr k
    refine ⟨⟨T, U⟩, ⟨ht _ (left_image _ h.property.1.1.1 k.property.1 D),
      hu _ (right_image _ h.property.1 k.property.1.1.1 D)⟩, ?_⟩
    intro g
    have hgk := isAdelicTestFunction_convolutionIntegral D.smooth g.property.1 k.property.1
    exact ⟨ht _ (left_image _ h.property.1.1.1 hgk D),
      hu _ (orbit_trans _ _ (right_image _ g.property.1 k.property.1.1.1 D)
        (right_image _ h.property.1 hgk.1.1 D))⟩

end Langlands.Stabilization.Spectral
