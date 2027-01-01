import Langlands.Representation.Aubert.General.CorrectedGradedReduction
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof
import Langlands.Representation.Geometric.RepresentedGeometricLemmaGeometryProof
import Langlands.Representation.Geometric.RepresentedParabolicSupportOrbit
import Langlands.Representation.Geometric.OpenSupportOrbitQuotient
import Langlands.Representation.Geometric.ClosedSubgroupOrbitOrdering
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Jacquet.LocalizationExactnessProof

/-!
# A fixed-cell expansion of the normalized twisted Jacquet trace

The lifts of the orbit quotients have support in the smallest open neighborhoods
of their cells. This permits a simultaneous splitting for all open supports, even
when the permutation induced by the twist does not preserve the chosen order.
-/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells

universe u
section Splitting
variable {I : Type} [LinearOrder I] [Fintype I]
  {W : Type u} [AddCommGroup W] [Module ℂ W]
  {Y : I → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]

/-- Eliminate the last coordinate first, using lifts supported in every open
union containing their cell. The projections vanish on open unions missing
the cell and agree with restriction on the initial segment. -/
private theorem splitSupports (O : Set I → Prop) (H : Set I → Submodule ℂ W)
    (ho : O Set.univ) (hlt : ∀ i, O (Set.Iio i))
    (hint : ∀ {s t}, O s → O t → O (s ∩ t))
    (hH : Monotone H) (h0 : H ∅ = ⊥) (h1 : H Set.univ = ⊤)
    (j : ∀ i, Y i →ₗ[ℂ] W) (r : ∀ i, W →ₗ[ℂ] Y i)
    (hj : ∀ i s, O s → i ∈ s → ∀ y, j i y ∈ H s)
    (hrj : ∀ i y, r i (j i y) = y)
    (hr : ∀ i w, w ∈ H (Set.Iio i) → r i w = 0)
    (hk : ∀ i s, O s → s ⊆ Set.Iic i → i ∈ s → ∀ w ∈ H s, r i w = 0 →
      w ∈ H (s ∩ Set.Iio i)) :
    ∃ p : ∀ i, W →ₗ[ℂ] Y i, (∑ i, j i ∘ₗ p i) = LinearMap.id ∧
      (∀ i s, O s → i ∉ s → ∀ w ∈ H s, p i w = 0) ∧
      (∀ i w, w ∈ H (Set.Iic i) → p i w = r i w) := by
  have aux (s : Finset I) (hs : O s) (P : Module.End ℂ W)
      (hp : ∀ t, O t → ∀ w ∈ H t, P w ∈ H (↑s ∩ t))
      (hid : ∀ w ∈ H s, P w = w) :
      ∃ p : ∀ i, W →ₗ[ℂ] Y i, (∑ i ∈ s, j i ∘ₗ p i) = P ∧
        (∀ i ∈ s, ∀ t, O t → i ∉ t → ∀ w ∈ H t, p i w = 0) ∧
        (∀ i ∈ s, ∀ w ∈ H (↑s ∩ Set.Iic i), p i w = r i w) := by
    induction s using Finset.strongInductionOn generalizing P with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hn
      · refine ⟨0, ?_, by simp, by simp⟩
        rw [Finset.sum_empty]
        ext w
        have hw := hp Set.univ ho w (by rw [h1]; trivial)
        simpa [h0, eq_comm] using hw
      let i := s.max' hn
      have hi : i ∈ s := s.max'_mem hn
      have hsi : (s : Set I) ⊆ Set.Iic i := fun _ h => s.le_max' _ h
      have he : (↑(s.erase i) : Set I) = ↑s ∩ Set.Iio i := by
        ext k
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_inter_iff, Set.mem_Iio]
        exact ⟨fun h => ⟨h.2, lt_of_le_of_ne (hsi h.2) h.1⟩, fun h => ⟨h.2.ne,h.1⟩⟩
      let b := r i ∘ₗ P
      let R := P - j i ∘ₗ b
      have hb (t : Set I) (ht : O t) (hit : i ∉ t) (w : W) (hw : w ∈ H t) : b w = 0 := by
        apply hr
        exact hH (show ↑s ∩ t ⊆ Set.Iio i from fun k h =>
          lt_of_le_of_ne (hsi h.1) (by rintro rfl; exact hit h.2)) (hp t ht w hw)
      have hR (t : Set I) (ht : O t) (w : W) (hw : w ∈ H t) : R w ∈ H (↑(s.erase i) ∩ t) := by
        rw [he, Set.inter_right_comm]
        change P w - j i (b w) ∈ _
        by_cases hit : i ∈ t
        · apply hk i _ (hint hs ht) (fun _ h => hsi h.1) ⟨hi,hit⟩
          · exact Submodule.sub_mem _ (hp t ht w hw) (hj i _ (hint hs ht) ⟨hi,hit⟩ _)
          · rw [map_sub, hrj]; exact sub_self _
        · rw [hb t ht hit w hw, map_zero, sub_zero]
          exact hH (show ↑s ∩ t ⊆ (↑s ∩ t) ∩ Set.Iio i from fun k h =>
            ⟨h, lt_of_le_of_ne (hsi h.1) (by rintro rfl; exact hit h.2)⟩) (hp t ht w hw)
      have hRid (w : W) (hw : w ∈ H (s.erase i)) : R w = w := by
        rw [he] at hw
        change P w - j i (r i (P w)) = w
        rw [hid w (hH Set.inter_subset_left hw), hr i w (hH Set.inter_subset_right hw),
          map_zero, sub_zero]
      obtain ⟨p,hp',hvan,hres⟩ := ih _ (Finset.erase_ssubset hi)
        (by rw [he]; exact hint hs (hlt i)) R hR hRid
      refine ⟨Function.update p i b, ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ hi, Function.update_self]
        have hsum : ∑ k ∈ s.erase i, j k ∘ₗ Function.update p i b k = R := by
          rw [← hp']
          exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hsum]; exact add_sub_cancel _ _
      · intro k hk
        by_cases h : k = i
        · subst k; rw [Function.update_self]; exact hb
        rw [Function.update_of_ne h]; exact hvan k (Finset.mem_erase.mpr ⟨h,hk⟩)
      · intro k hk w hw
        by_cases h : k = i
        · subst k; rw [Function.update_self]; exact congrArg (r i) (hid w (hH Set.inter_subset_left hw))
        rw [Function.update_of_ne h]
        apply hres k (Finset.mem_erase.mpr ⟨h,hk⟩)
        rw [he]
        exact hH (show ↑s ∩ Set.Iic k ⊆ (↑s ∩ Set.Iio i) ∩ Set.Iic k from fun _ hx => ⟨⟨hx.1, lt_of_le_of_lt hx.2 (lt_of_le_of_ne (hsi hk) h)⟩,hx.2⟩) hw
  simpa only [Finset.coe_univ, Set.univ_inter, Finset.mem_univ, forall_true_left] using
    aux Finset.univ (by simpa using ho) LinearMap.id (by simp) (by intros; rfl)
end Splitting

section Maps
variable {V W Y : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

private theorem factorMap (f : V →ₗ[ℂ] W) (g : V →ₗ[ℂ] Y)
    (h : ∀ v, f v = 0 → g v = 0) : ∃ r : W →ₗ[ℂ] Y, ∀ v, r (f v) = g v := by
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩
  obtain ⟨a,ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  obtain ⟨r,hr⟩ := (g.comp a).exists_extend
  refine ⟨r,fun v => ?_⟩
  refine (LinearMap.congr_fun hr (f.rangeRestrict v)).trans (sub_eq_zero.mp ?_)
  rw [LinearMap.comp_apply, ← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun ha (f.rangeRestrict v))

open Aubert.General.CorrectedFiltration Jacquet.Localization
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q U : Subgroup G} {ρ : Representation ℂ G V} {τ : Representation ℂ Q Y}

/-- Descend the restriction on the image of a subrepresentation in coinvariants
and extend the resulting linear map to the ambient space. -/
private theorem descendRestriction (hU : U ≤ Q) (hc : IsLimitOfCompactSubgroups (U.subgroupOf Q))
    (hρ : IsSmooth ρ) (S : Subrepresentation (ρ.comp Q.subtype))
    (R : S.toRepresentation.IntertwiningMap τ) :
    ∃ r : Jacquet.Coinvariants ρ U →ₗ[ℂ] Jacquet.Coinvariants τ (U.subgroupOf Q),
      ∀ v : S.toSubmodule, r (Jacquet.mk ρ U v) = Jacquet.mk τ (U.subgroupOf Q) (R v) := by
  apply factorMap ((Jacquet.mk ρ U).comp S.toSubmodule.subtype)
    ((Jacquet.mk τ (U.subgroupOf Q)).comp R.toLinearMap)
  intro v hv
  have h := (Jacquet.mk_eq_zero ρ U v).mp hv
  rw [← relations_one] at h
  have hs := mem_relations_subrepresentation hU hc hρ S v h
  rw [relations_one] at hs
  apply (Jacquet.mk_eq_zero _ _ _).mpr
  have le : Jacquet.relations S.toRepresentation (U.subgroupOf Q) ≤
      (Jacquet.relations τ (U.subgroupOf Q)).comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,w⟩,rfl⟩
    change R (S.toRepresentation a.val w - w) ∈ Jacquet.relations τ (U.subgroupOf Q)
    rw [map_sub, R.isIntertwining]
    exact Jacquet.sub_mem_relations _ _ a _
  exact le hs

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem liftRelation (S : Subrepresentation (ρ.comp Q.subtype))
    (R : S.toRepresentation.IntertwiningMap τ) (hs : Function.Surjective R)
    (v : S.toSubmodule) (h : Jacquet.mk τ (U.subgroupOf Q) (R v) = 0) :
    ∃ w : S.toSubmodule, R w = 0 ∧ Jacquet.mk ρ U w = Jacquet.mk ρ U v := by
  rw [Jacquet.mk_eq_zero, ← relations_one, ← relations_map_of_surjective _ _ R hs] at h
  obtain ⟨a,ha,he⟩ := h
  have hz := relations_subrepresentation_le ρ S a ha
  rw [relations_one, ← Jacquet.mk_eq_zero] at hz
  refine ⟨v - a, by rw [map_sub, show R a = R v from he, sub_self], ?_⟩
  rw [Submodule.coe_sub, map_sub, hz, sub_zero]

variable [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

private theorem integrated_mem (hρ : IsAdmissible ρ) (S : Subrepresentation ρ)
    (f : HarmonicAnalysis.SchwartzBruhat G) (v : V) (hv : v ∈ S.toSubmodule) :
    Hecke.integratedAction μ ρ hρ.1 f v ∈ S.toSubmodule := by
  let i : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  have hs := isAdmissible_of_injective i Subtype.val_injective hρ
  exact (Hecke.integratedAction_intertwiner μ hs.1 hρ.1 i f ⟨v,hv⟩) ▸
    (Hecke.integratedAction μ S.toRepresentation hs.1 f ⟨v,hv⟩).property

set_option linter.overlappingInstances false in
private theorem quotientAction [LocallyCompactSpace G] [NonarchimedeanGroup G] (hρ : IsAdmissible ρ) (S : Subrepresentation ρ)
    (p : V →ₗ[ℂ] W) (j : W →ₗ[ℂ] V) (hj : ∀ y, j y ∈ S.toSubmodule)
    (hpj : ∀ y, p (j y) = y)
    (h : ∀ g v, v ∈ S.toSubmodule → p v = 0 → p (ρ g v) = 0) :
    ∃ (σ : Representation ℂ G W) (hσ : IsAdmissible σ),
      (∀ g v, v ∈ S.toSubmodule → σ g (p v) = p (ρ g v)) ∧
      (∀ f v, v ∈ S.toSubmodule → p (Hecke.integratedAction μ ρ hρ.1 f v) =
        Hecke.integratedAction μ σ hσ.1 f (p v)) := by
  let a := fun g => p ∘ₗ ρ g ∘ₗ j
  have ha (g : G) (v : V) (hv : v ∈ S.toSubmodule) : a g (p v) = p (ρ g v) := by
    have e := h g (j (p v) - v) (S.toSubmodule.sub_mem (hj _) hv) (by rw [map_sub,hpj,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at e
    exact e
  let σ : Representation ℂ G W := {
    toFun := a
    map_one' := by ext w; simp [a, hpj]
    map_mul' := by
      intro g k; ext w
      change a (g*k) w = a g (p (ρ k (j w)))
      rw [ha g _ (S.apply_mem_toSubmodule k (hj w))]
      simp [a] }
  let i : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let b : S.toRepresentation.IntertwiningMap σ :=
    ⟨p.comp S.toSubmodule.subtype, fun g => LinearMap.ext fun v => (ha g v v.property).symm⟩
  have hs := isAdmissible_of_injective i Subtype.val_injective hρ
  have hσ := isAdmissible_of_surjective_coefficients
    (Aubert.General.compactOpenCofinal_of_nonarchimedean G) b (fun y => ⟨⟨j y,hj y⟩,hpj y⟩) hs
  refine ⟨σ, hσ, ha, fun f v hv => ?_⟩
  exact (congrArg p (Hecke.integratedAction_intertwiner μ hs.1 hρ.1 i f ⟨v,hv⟩)).symm.trans
    (Hecke.integratedAction_intertwiner μ hs.1 hσ.1 b f ⟨v,hv⟩)
end Maps

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  (C : SourceLevi M L) (D : SourceLevi M N)
local notation "G₀" => rationalPoints M.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "I₀" => Cosets C D
local notation "P₀" => parabolic D
local notation "Q₀" => parabolic C
local notation "d₀" => project C D

private theorem closedP : IsClosed (Q₀ : Set G₀) :=
  isClosed_pointImage C.L.incl C.L.parabolic.isClosedSubgroup

private theorem finiteCells : Finite I₀ := by
  obtain ⟨n,e,_⟩ := representedGeometricLemmaGeometry F M.G M.D.reductive
    _ _ _ _ _ _ D.L.incl D.L.levi D.L.radical D.L.parabolic D.L.rational D.L.unipotent
    D.L.decomposition C.L.incl C.L.levi C.L.radical C.L.parabolic C.L.rational C.L.unipotent
    C.L.decomposition
  exact Finite.of_surjective e e.surjective

private def cellsOpen (s : Set I₀) : Prop := IsOpen (d₀ ⁻¹' s)
private theorem interOpen {s t : Set I₀} (hs : cellsOpen C D s) (ht : cellsOpen C D t) :
    cellsOpen C D (s ∩ t) := IsOpen.inter hs ht

private theorem orderCells : ∃ _ : LinearOrder I₀,
    (∀ i, cellsOpen C D (Set.Iio i)) ∧ (∀ i, cellsOpen C D (Set.Iic i)) := by
  obtain ⟨n,⟨s⟩⟩ := Geometric.closedSubgroupOrbitOrdering G₀ P₀ Q₀
    (closedP D) (closedP C) (finiteCells C D)
  let e := s.doubleCosetEquiv.symm
  let := LinearOrder.lift' e e.injective
  have ho (k : Fin (n+1)) : cellsOpen C D {i | (e i).val < k.val} := by
    have he : d₀ ⁻¹' {i | (e i).val < k.val} =
        Induction.quotientMap P₀ ⁻¹' s.initialOrbits k := by
      ext x
      change (e (d₀ x)).val < k.val ↔ ∃ i : Fin n, i.val < k.val ∧
        Induction.quotientMap P₀ x ∈ Geometric.cosetOrbit P₀ Q₀ (s.representative i)
      simp only [Geometric.quotientMap_mem_cosetOrbit_iff]
      constructor
      · exact fun h => ⟨_, h, s.doubleCosetEquiv.apply_symm_apply _⟩
      · rintro ⟨i,hi,he⟩
        change s.doubleCosetEquiv i = d₀ x at he
        rw [← he, show e (s.doubleCosetEquiv i) = i from e.apply_symm_apply _]
        exact hi
    unfold cellsOpen
    rw [he]
    exact (s.initial_open k).preimage continuous_quotient_mk'
  refine ⟨inferInstance,fun i => ho (e i).castSucc,fun i => ?_⟩
  change cellsOpen C D {k | (e k).val ≤ (e i).val}
  simpa only [Fin.val_succ, Nat.lt_succ_iff] using ho (e i).succ

/-- The least open neighborhood of a cell in the double quotient. -/
private def tiny (i : I₀) : Set I₀ := {k | ∀ s, cellsOpen C D s → i ∈ s → k ∈ s}
private theorem tinyOpen (i : I₀) : cellsOpen C D (tiny C D i) := by
  let := finiteCells C D
  let S := {s : Set I₀ // cellsOpen C D s ∧ i ∈ s}
  have he : d₀ ⁻¹' tiny C D i = ⋂ s : S, d₀ ⁻¹' s.val := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h s => h _ s.property.1 s.property.2, fun h s ho hi => h ⟨s,ho,hi⟩⟩
  unfold cellsOpen
  rw [he]
  exact isOpen_iInter_of_finite fun s => s.property.1
private theorem selfTiny (i : I₀) : i ∈ tiny C D i := fun _ _ h => h
private theorem tinySub (i : I₀) {s : Set I₀} (hs : cellsOpen C D s) (hi : i ∈ s) :
    tiny C D i ⊆ s := fun _ h => h s hs hi

private theorem moveP (q : Q₀) : ∃ q' : Q₀, C.L.z * α₀ q.val = q'.val * C.L.z := by
  let m := (InducedSections.leviEquiv C).symm ((InducedSections.decomp C).projection q)
  have hm : C.L.chart.i m = ((InducedSections.decomp C).projection q).val := by
    rw [C.L.points]; exact congrArg Subtype.val ((InducedSections.leviEquiv C).apply_symm_apply _)
  let a : C.L.chart.U := ⟨(C.L.chart.i m)⁻¹ * q.val, by
    rw [hm,C.L.range]; exact (InducedSections.decomp C).projection_inv_mul_mem q⟩
  let m' := rationalPoints.mapEquiv L.α m
  have h := C.L.chart.right 1 m
  change C.L.chart.j (1 * m') = C.L.chart.j 1 * α₀ (C.L.chart.i m) at h
  rw [one_mul, C.L.origin, C.L.origin, map_one, one_mul] at h
  have he : C.L.chart.i m * a.val = q.val := mul_inv_cancel_left _ _
  refine ⟨⟨C.L.chart.i m' * (C.L.chart.adU 1 a).val, (parabolic C).mul_mem ?_ ?_⟩, ?_⟩
  · rw [C.L.points]; exact (leviToParabolicPoints C.L.incl C.L.levi m').property
  · apply (InducedSections.decomp C).unipotent_le
    exact (show C.L.chart.U = pointImage (C.L.radical ≫ C.L.incl) from C.L.range) ▸
      (C.L.chart.adU 1 a).property
  · rw [← he, map_mul, ← mul_assoc, ← h, mul_assoc, TemperedInduction.originU]
    exact (mul_assoc _ _ _).symm

private def move : G₀ ≃ₜ G₀ :=
  ((rationalTwist M.α).continuousAd D.L.chart.ambient D.L.z).toHomeomorph.trans
    ((Homeomorph.mulRight D.L.z).trans (Homeomorph.mulRight C.L.z⁻¹))
private theorem move_apply (x : G₀) : move C D x = D.L.z * α₀ x * C.L.z⁻¹ :=
  congrArg (· * C.L.z⁻¹) ((rationalTwist M.α).right_eq_left_ad D.L.z x).symm

private def turn : I₀ → I₀ := Quotient.lift (fun x => d₀ (move C D x)) (by
  intro x y h
  obtain ⟨p,hp,q,hq,rfl⟩ := DoubleCoset.eq.mp (show d₀ x = d₀ y from Quotient.sound h)
  obtain ⟨p',hp'⟩ := moveP D ⟨p,hp⟩
  obtain ⟨q',hq'⟩ := moveP C ⟨q,hq⟩
  apply DoubleCoset.eq.mpr
  refine ⟨_,p'.property,_,q'.property,?_⟩
  change D.L.z * α₀ p = _ at hp'
  change C.L.z * α₀ q = _ at hq'
  rw [move_apply,move_apply,map_mul,map_mul,← mul_assoc,← mul_assoc,hp',
    show α₀ q = C.L.z⁻¹ * q'.val * C.L.z by rw [mul_assoc,← hq',inv_mul_cancel_left]]
  group)

private theorem turn_bij : Function.Bijective (turn C D) := by
  let := finiteCells C D
  apply Finite.surjective_iff_bijective.mp
  intro i
  induction i using Quotient.inductionOn with
  | h x => exact ⟨d₀ ((move C D).symm x),congrArg d₀ ((move C D).apply_symm_apply x)⟩

private theorem fixed_iff (i : I₀) : Fixed C D i ↔ turn C D i = i := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    change d₀ (move C D x) = _
    rwa [move_apply]
  · induction i using Quotient.inductionOn with
    | h x =>
      intro h
      exact ⟨x,rfl, by rw [← move_apply]; exact h⟩

private theorem turnTiny (i : I₀) : turn C D '' tiny C D i = tiny C D (turn C D i) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨k,hk,rfl⟩ s hs hi
    exact hk (turn C D ⁻¹' s) (IsOpen.preimage (move C D).continuous hs) hi
  · apply tinySub
    · unfold cellsOpen
      have h : d₀ ⁻¹' (turn C D '' tiny C D i) = move C D '' (d₀ ⁻¹' tiny C D i) := by
        ext x
        obtain ⟨y,rfl⟩ := (move C D).surjective x
        change turn C D (d₀ y) ∈ turn C D '' tiny C D i ↔ _
        constructor
        · rintro ⟨k,hk,he⟩
          exact ⟨y, show d₀ y ∈ tiny C D i from (turn_bij C D).1 he ▸ hk, rfl⟩
        · rintro ⟨z,hz,he⟩
          obtain rfl := (move C D).injective he
          exact Set.mem_image_of_mem _ hz
      rw [h]
      exact (move C D).isOpenMap _ (tinyOpen C D i)
    · exact Set.mem_image_of_mem _ (selfTiny C D i)

private theorem moved [LinearOrder I₀] (ho : ∀ i, cellsOpen C D (Set.Iic i))
    (i : I₀) (hi : ¬Fixed C D i) : i ∉ tiny C D (turn C D i) := by
  let := finiteCells C D
  intro h
  have he := Set.eq_of_subset_of_ncard_le (tinySub C D i (tinyOpen C D _) h)
    (by rw [← turnTiny, Set.ncard_image_of_injective _ (turn_bij C D).1])
  apply hi
  apply (fixed_iff C D i).mpr
  apply le_antisymm
  · apply tinySub C D i (ho i) le_rfl
    rw [he]; exact selfTiny _ _ _
  · exact tinySub C D _ (ho _) le_rfl h

private def projectLeft : Induction.LeftQuotient P₀ → I₀ :=
  QuotientIntegration.descend P₀ d₀ (fun p x => DoubleCoset.mk_mem_mul p x)

private theorem pullOpen (s : Set I₀) (hs : cellsOpen C D s) :
    IsOpen (projectLeft C D ⁻¹' s) :=
  (QuotientIntegration.leftQuotient_isOpenQuotientMap P₀).isQuotientMap.isOpen_preimage.mp hs

private theorem projectRight (q : Q₀) (y : Induction.LeftQuotient P₀) :
    projectLeft C D (Induction.quotientRight P₀ q.val y) = projectLeft C D y := by
  induction y using Quotient.inductionOn with
  | h y => exact DoubleCoset.mk_mul_mem q y

private def pair [LinearOrder I₀] (i : I₀) (x : G₀) (hx : d₀ x = i)
    (hlt : cellsOpen C D (Set.Iio i)) (s : Set I₀) (hs : cellsOpen C D s)
    (hle : s ⊆ Set.Iic i) (hi : i ∈ s) : Geometric.OpenOrbitSupportPair P₀ Q₀ x⁻¹ where
  lower := projectLeft C D ⁻¹' (s ∩ Set.Iio i)
  upper := projectLeft C D ⁻¹' s
  lower_invariant q y h := by rw [Set.mem_preimage, projectRight]; exact h
  upper_invariant q y h := by rw [Set.mem_preimage, projectRight]; exact h
  lower_open := pullOpen C D _ (interOpen C D hs hlt)
  upper_open := pullOpen C D _ hs
  lower_subset_upper := Set.preimage_mono Set.inter_subset_left
  difference := by
    ext y
    induction y using Quotient.inductionOn with
    | h y =>
      change d₀ y ∈ s ∧ ¬(d₀ y ∈ s ∧ d₀ y < i) ↔
        Induction.quotientMap P₀ y ∈ Geometric.cosetOrbit P₀ Q₀ x⁻¹
      rw [Geometric.quotientMap_mem_cosetOrbit_iff, inv_inv]
      change _ ↔ d₀ x = d₀ y
      rw [hx]
      exact ⟨fun h => (le_antisymm (hle h.1) (le_of_not_gt fun hl => h.2 ⟨h.1,hl⟩)).symm,
        fun he => ⟨he ▸ hi, fun h => (ne_of_lt h.2) he.symm⟩⟩

variable (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (rationalPoints M.G) V}

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

/-- The action and evaluation coordinates supplied by the compact model. -/
private structure Picture (ρ : Representation ℂ G₀ V) where
  E : V ≃ₗ[ℂ] Induction.CompactFunctions P₀ (coefficient D π)
  equiv : ∀ g v, E (ρ g v) = Induction.compactInduced _ (coefficient D π) g (E v)

variable {D π}
variable (a : Picture D π ρ)
private def ev (v : V) (x : G₀) : π := Induction.eval P₀ (coefficient D π) (a.E v).val x
private theorem ev_act (v : V) (x g : G₀) : ev a (ρ g v) x = ev a v (x*g) := by
  unfold ev; rw [a.equiv]; rfl
private theorem ev_ext {v w : V} (h : ∀ x, ev a v x = ev a w x) : v = w :=
  a.E.injective (Subtype.ext (Subtype.ext (Subtype.ext (funext h))))
private theorem ev_smul (c : ℂ) (v : V) (x : G₀) : ev a (c • v) x = c • ev a v x := by
  unfold ev; rw [map_smul]; rfl
private theorem ev_zero (x : G₀) : ev a 0 x = 0 := by unfold ev; rw [map_zero]; rfl

private def support (s : Set I₀) : Subrepresentation (ρ.comp (parabolic C).subtype) where
  toSubmodule := {
    carrier := {v | ∀ x, ev a v x ≠ 0 → d₀ x ∈ s}
    zero_mem' := fun x h => (h (ev_zero a x)).elim
    add_mem' := by
      intro v w hv hw x h
      by_cases e : ev a v x = 0
      · apply hw x; intro ew; apply h
        unfold ev; rw [map_add]
        change ev a v x + ev a w x = 0
        rw [e, ew, add_zero]
      exact hv x e
    smul_mem' := fun c v hv x h => hv x fun e => h (by rw [ev_smul,e,smul_zero]) }
  apply_mem_toSubmodule := by
    intro q v hv x h
    rw [← show d₀ (x*q.val) = d₀ x from DoubleCoset.mk_mul_mem q x]
    apply hv
    rwa [← ev_act]

private theorem supp_mono {s t : Set I₀} (h : s ⊆ t) :
    (support C a s).toSubmodule ≤ (support C a t).toSubmodule :=
  fun _ hv x hx => h (hv x hx)

local notation "q₀" => Jacquet.mk ρ C.L.chart.U
private def imageS (s : Set I₀) := (support C a s).toSubmodule.map q₀
private theorem image_mono : Monotone (imageS C a) :=
  fun _ _ h => Submodule.map_mono (supp_mono C a h)
private theorem image_empty : imageS C a ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨v,hv,rfl⟩
  have ez : v = 0 := ev_ext a fun x => by
    rw [ev_zero]; exact by_contra fun h => hv x h
  rw [ez,map_zero]; exact Submodule.zero_mem _
private theorem image_full : imageS C a Set.univ = ⊤ := by
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨v,rfl⟩ := Jacquet.mk_surjective ρ C.L.chart.U w
  exact ⟨v,fun _ _ => trivial,rfl⟩

private theorem sec_ext (x : G₀) {v w : Sections C D x π}
    (h : ∀ q, value C D x π v q = value C D x π w q) : v = w :=
  Subtype.ext (Subtype.ext (Subtype.ext (funext h)))

set_option maxHeartbeats 850000 in
private theorem restrictSection [LinearOrder I₀] (i : I₀) (x : G₀) (hx : d₀ x = i)
    (hlt : cellsOpen C D (Set.Iio i)) (s : Set I₀) (hs : cellsOpen C D s)
    (hle : s ⊆ Set.Iic i) (hi : i ∈ s) :
    ∃ R : (support C a s).toRepresentation.IntertwiningMap (action C D x π),
      Function.Surjective R ∧ (∀ v q, value C D x π (R v) q = ev a v.val (x*q.val)) ∧
      ∀ v, R v = 0 ↔ v.val ∈ (support C a (s ∩ Set.Iio i)).toSubmodule := by
  let b := pair C D i x hx hlt s hs hle hi
  let A : SmoothRep.{0,0,u} ℂ P₀ := SmoothRep.of (coefficient D π)
    (isSmooth_leviInducingFunctor_obj D.L.incl D.L.levi D.L.radical D.L.parabolic
      D.L.unipotent D.L.rational D.L.decomposition π)
  let J := (Geometric.supportSubfunctor P₀ Q₀ b.upper b.upper_invariant).obj A
  let F : (support C a s).toSubmodule →ₗ[ℂ] J.toSubmodule :=
    (a.E.toLinearMap.comp (support C a s).toSubmodule.subtype).codRestrict J.toSubmodule (fun v => v.property)
  let r := ((b.restriction (closedP D) (closedP C)).app A).hom
  let R : (support C a s).toRepresentation.IntertwiningMap (action C D x π) := {
    toLinearMap := r.toLinearMap.comp F
    isIntertwining' := by
      intro q; apply LinearMap.ext; intro v
      exact (congrArg r (show F ((support C a s).toRepresentation q v) = J.toRepresentation q (F v)
        from Subtype.ext (a.equiv q.val v.val))).trans (r.isIntertwining _ _ q (F v)) }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨f,hf⟩ := b.restriction_surjective (closedP D) (closedP C) A y
    have hv : a.E.symm f.val ∈ (support C a s).toSubmodule := by
      intro g hg
      unfold ev at hg; rw [a.E.apply_symm_apply] at hg
      exact f.property g hg
    exact ⟨⟨_,hv⟩,(congrArg r (show F ⟨_,hv⟩ = f from Subtype.ext (a.E.apply_symm_apply f.val))).trans hf⟩
  · intro v q
    change ev a v.val ((x⁻¹)⁻¹ * q.val) = _
    rw [inv_inv]
  · exact fun v => (b.restriction_kernel (closedP D) (closedP C) A (F v)).symm

private abbrev rad := parabolicRadicalPoints C.L.incl C.L.radical
private abbrev orbitQ (x : G₀) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) :=
  Jacquet.mk (action C D x π) (rad C)
private abbrev Y (x : G₀) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) :=
  Jacquet.Coinvariants (action C D x π) (rad C)
local notation "W₀" => Jacquet.Coinvariants ρ C.L.chart.U

private theorem descend (hρ : IsSmooth ρ) (s : Set I₀) (x : G₀)
    (R : (support C a s).toRepresentation.IntertwiningMap (action C D x π)) :
    ∃ r : W₀ →ₗ[ℂ] Y C (D := D) x π, ∀ v : (support C a s).toSubmodule,
      r (q₀ v) = orbitQ C (D := D) x π (R v) := by
  have aux (U : Subgroup G₀) (h : C.L.chart.U = U) :
      ∃ r : Jacquet.Coinvariants ρ U →ₗ[ℂ] Y C (D := D) x π, ∀ v : (support C a s).toSubmodule,
        r (Jacquet.mk ρ U v) = orbitQ C (D := D) x π (R v) := by
    have eq : U = pointImage (C.L.radical ≫ C.L.incl) := h.symm.trans C.L.range
    rw [eq]
    exact descendRestriction (pointImage_comp_le C.L.incl C.L.radical)
      (isLimitOfCompactSubgroups_subgroupOf _ _ (closedP C)
        (isLimitOfCompactSubgroups_pointImage_radical C.L.incl C.L.radical
          C.L.parabolic.isClosedSubgroup C.L.unipotent.1)) hρ _ R
  exact aux _ rfl

private theorem liftOrbit (s : Set I₀) (x : G₀)
    (R : (support C a s).toRepresentation.IntertwiningMap (action C D x π))
    (hs : Function.Surjective R) (v : (support C a s).toSubmodule)
    (h : orbitQ C (D := D) x π (R v) = 0) :
    ∃ w : (support C a s).toSubmodule, R w = 0 ∧ q₀ w = q₀ v := by
  obtain ⟨w,hw,he⟩ := liftRelation (U := pointImage (C.L.radical ≫ C.L.incl)) _ R hs v h
  refine ⟨w,hw,?_⟩
  rw [C.L.range]; exact he

local notation "Y₀" => Y C (D := D)
local notation "q₁" => orbitQ C (D := D)

private theorem rightInverse {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (p : X →ₗ[ℂ] Y) (hp : Function.Surjective p) :
    ∃ l : Y →ₗ[ℂ] X, ∀ y, p (l y) = y := by
  obtain ⟨l,hl⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨l,LinearMap.congr_fun hl⟩

-- Restrict on the whole weak prefix, but choose the lifts on the smallest open.
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2500000 in
private theorem coordinates [LinearOrder I₀] (hρ : IsSmooth ρ) (i : I₀) (x : G₀) (hx : d₀ x = i)
    (hlt : cellsOpen C D (Set.Iio i)) (hle : cellsOpen C D (Set.Iic i)) :
    ∃ (j : Y₀ x π →ₗ[ℂ] W₀) (r : W₀ →ₗ[ℂ] Y₀ x π),
      (∀ s, cellsOpen C D s → i ∈ s → ∀ y, j y ∈ imageS C a s) ∧
      (∀ y, r (j y) = y) ∧
      (∀ w ∈ imageS C a (Set.Iio i), r w = 0) ∧
      (∀ s, cellsOpen C D s → s ⊆ Set.Iic i → i ∈ s → ∀ w ∈ imageS C a s, r w = 0 →
        w ∈ imageS C a (s ∩ Set.Iio i)) ∧
      ∃ R : (support C a (tiny C D i)).toRepresentation.IntertwiningMap (action C D x π),
        Function.Surjective R ∧ (∀ v q, value C D x π (R v) q = ev a v.val (x*q.val)) ∧
        (∀ v, R v = 0 ↔ v.val ∈ (support C a (tiny C D i ∩ Set.Iio i)).toSubmodule) ∧
        ∀ v, r (q₀ v.val) = q₁ x π (R v) := by
  have hh := restrictSection C a i x hx hlt (Set.Iic i) hle Set.Subset.rfl (Set.mem_Iic.mpr le_rfl)
  let F₁ := hh.choose
  have hf := hh.choose_spec.2.1
  have hker := hh.choose_spec.2.2
  have hd := descend C a hρ (Set.Iic i) x F₁
  let r := hd.choose
  have hr := hd.choose_spec
  have hres (s : Set I₀) (hs : s ⊆ Set.Iic i)
      (R : (support C a s).toRepresentation.IntertwiningMap (action C D x π))
      (he : ∀ v q, value C D x π (R v) q = ev a v.val (x*q.val)) (v : (support C a s).toSubmodule) :
      r (q₀ v.val) = q₁ x π (R v) := by
    let w : (support C a (Set.Iic i)).toSubmodule := ⟨v.val,supp_mono C a hs v.property⟩
    exact (hr w).trans (congrArg (q₁ x π) (sec_ext C x (fun q => (hf w q).trans (he v q).symm)))
  have ht := tinySub C D i hle (Set.mem_Iic.mpr le_rfl)
  have hR := restrictSection C a i x hx hlt _ (tinyOpen C D i) ht (selfTiny C D i)
  let R := hR.choose
  have hs := hR.choose_spec.1
  have he := hR.choose_spec.2.1
  have hk := hR.choose_spec.2.2
  let p := (q₁ x π).comp R.toLinearMap
  have hp : Function.Surjective p := (Jacquet.mk_surjective _ _).comp hs
  let l := (rightInverse p hp).choose
  have hl := (rightInverse p hp).choose_spec
  refine ⟨q₀ ∘ₗ (support C a (tiny C D i)).toSubmodule.subtype ∘ₗ l, r,
    fun s ho hi y => ⟨_,supp_mono C a (tinySub C D i ho hi) (l y).property,rfl⟩,
    fun y => (hres _ ht R he (l y)).trans (hl y), ?_, ?_, R,hs,he,hk,hres _ ht R he⟩
  · rintro _ ⟨v,hv,rfl⟩
    let w : (support C a (Set.Iic i)).toSubmodule := ⟨v, supp_mono C a Set.Iio_subset_Iic_self hv⟩
    have hz := (hker w).mpr (supp_mono C a (s := Set.Iio i) (t := Set.Iic i ∩ Set.Iio i)
      (fun _ h => ⟨le_of_lt h,h⟩) hv)
    exact (hr w).trans (by rw [hz,map_zero])
  · rintro s ho hu hi _ ⟨v,hv,rfl⟩ hz
    have hh' := restrictSection C a i x hx hlt s ho hu hi
    let R' := hh'.choose
    have hs' := hh'.choose_spec.1
    have he' := hh'.choose_spec.2.1
    have hk' := hh'.choose_spec.2.2
    obtain ⟨w,hw,hw'⟩ := liftOrbit C a s x R' hs' ⟨v,hv⟩ ((hres _ hu R' he' ⟨v,hv⟩).symm.trans hz)
    exact ⟨w.val,(hk' w).mp hw,hw'⟩

variable {A : Module.End ℂ π} {B : Module.End ℂ V}

private def Origin (A : Module.End ℂ π) (B : Module.End ℂ V) : Prop :=
  ∀ v y, ev a (B v) (D.L.z * α₀ y) = ((M.D.ω y : ℂ) * (D.L.chart.root 1 : ℂ)) • A (ev a v y)

private theorem intertwine (hb : Origin a A B) (g : G₀) (v : V) :
    ρ (α₀ g) (B v) = (M.D.ω g : ℂ) • B (ρ g v) := by
  apply ev_ext a; intro x
  obtain ⟨y,hy⟩ := (α₀).surjective (D.L.z⁻¹ * x)
  rw [← show D.L.z * α₀ y = x by rw [hy,mul_inv_cancel_left], ev_act, mul_assoc,
    ← map_mul, hb, ev_smul, hb, ev_act, smul_smul, map_mul, Units.val_mul, mul_assoc,
    mul_left_comm]

include a in
private theorem length [CharZero F] (hπ : π.HasFiniteLength) (hρ : IsAdmissible ρ) :
    (SmoothRep.of ρ hρ.1).HasFiniteLength := by
  let R := (leviInductionFunctor D.L.incl D.L.levi D.L.radical D.L.parabolic
    D.L.unipotent D.L.rational D.L.decomposition).obj π
  have hr : R.HasFiniteLength := leviInductionFiniteLength F M.G M.D.reductive _ _ _ D.L.incl
    D.L.levi D.L.radical D.L.parabolic D.L.rational D.L.unipotent D.L.decomposition π hπ
  let e : ρ.IntertwiningMap R.representation := {
    toFun v := (a.E v).val
    map_add' v w := congrArg Subtype.val (map_add a.E v w)
    map_smul' c v := congrArg Subtype.val (map_smul a.E c v)
    isIntertwining' g := LinearMap.ext fun v => congrArg Subtype.val (a.equiv g v) }
  have hi : Function.Injective e := fun _ _ h => a.E.injective (Subtype.ext h)
  exact IsFiniteLength.of_injective hr
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e) hi

private abbrev shift (B : Module.End ℂ V) (ρ : Representation ℂ G₀ V) := (ρ C.L.z).comp B

private structure Normal (ρ : Representation ℂ G₀ V) (B : Module.End ℂ V) where
  σ : Representation ℂ (rationalPoints L.G) (Jacquet.Coinvariants ρ C.L.chart.U)
  adm : IsAdmissible σ
  b : Module.End ℂ (Jacquet.Coinvariants ρ C.L.chart.U)
  act : ∀ m v, σ m (Jacquet.mk ρ C.L.chart.U v) = ((C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ)) •
    Jacquet.mk ρ C.L.chart.U (ρ (C.L.chart.i m) v)
  twist : ∀ v, b (Jacquet.mk ρ C.L.chart.U v) = (C.L.chart.root 1 : ℂ)⁻¹ • Jacquet.mk ρ C.L.chart.U (shift C B ρ v)
  prop : ∀ m w, σ (rationalPoints.mapEquiv L.α m) (b w) = (L.D.ω m : ℂ) • b (σ m w)

private theorem normal [CharZero F] (hπ : π.HasFiniteLength) (hρ : IsAdmissible ρ)
    (hb : Origin a A B) : Nonempty (Normal C ρ B) := by
  obtain ⟨σ,b,ha,_,hs,ht,hi⟩ := Separation.sourceJacquetAction C (SmoothRep.of ρ hρ.1)
    (length a hπ hρ) B (intertwine a hb)
  exact ⟨σ,ha,b,hs,ht,hi⟩

section Modulus
open InducedSections
open scoped NNReal ENNReal
variable (D)

-- The half modulus calculation of InducedSections only needs the chart.
private theorem rootRatio (m : rationalPoints N.G)
    (hn : D.L.chart.i m ∈ Subgroup.normalizer (D.L.chart.U : Set (rationalPoints M.G))) :
    D.L.chart.root m / D.L.chart.root 1 = NNReal.sqrt
      (HaarModulus.closedNormalizerCharacter D.L.chart.U D.L.chart.closed
        ⟨D.L.chart.i m, hn⟩ : ℝ≥0) := by
  let := D.L.chart.closed.locallyCompactSpace
  have he : D.L.chart.adU m = (D.L.chart.adU 1).trans
      (HaarModulus.normalizerConj D.L.chart.U ⟨D.L.chart.i m, hn⟩) := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    rw [ContinuousMulEquiv.trans_apply, HaarModulus.normalizerConj_apply,
      D.L.chart.restrict, D.L.chart.restrict, D.L.origin, D.L.origin, map_one, one_mul]
    exact DFunLike.congr_fun ((rationalTwist M.α).ad_left D.L.z (D.L.chart.i m)) u.val
  have : SecondCountableTopology (rationalPoints M.G) := inferInstance
  have : TopologicalSpace.MetrizableSpace (rationalPoints M.G) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace D.L.chart.U :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (D.L.chart.U : Set (rationalPoints M.G))
  have : SigmaCompactSpace D.L.chart.U := inferInstance
  have hs (y : rationalPoints N.G) := haarScale D.L.chart.du _ _
    (D.L.chart.positive y) (D.L.chart.modulus y)
  have a := hs m
  rw [he, mulEquivHaarChar_trans, hs] at a
  rw [HaarModulus.closedNormalizerCharacter_eq, HaarModulus.normalizerCharacter_apply]
  conv_lhs => rw [← NNReal.sqrt_sq (D.L.chart.root m / D.L.chart.root 1)]
  rw [div_pow, ← a, mul_div_cancel_left₀ _ (pow_ne_zero 2 (D.L.chart.positive 1).ne')]
  congr 2
  · exact BorelSpace.measurable_eq
  · apply proof_irrel_heq

private theorem halfOnLevi {U : Subgroup (rationalPoints M.G)}
    (hU : D.L.chart.U = U) (hc : IsClosed (U : Set (rationalPoints M.G)))
    (hn : pointImage (D.L.levi ≫ D.L.incl) ≤ Subgroup.normalizer (U : Set (rationalPoints M.G)))
    (m : rationalPoints N.G) :
    (HaarModulus.closedHalfCharacter U hc _ hn (leviEquiv D m) : ℂ) =
      (D.L.chart.root m : ℂ) / (D.L.chart.root 1 : ℂ) := by
  subst U
  have eq : D.L.chart.i m = (leviEquiv D m).val := D.L.points m
  have hr := rootRatio D m (eq.symm ▸ hn (leviEquiv D m).property)
  simp only [eq] at hr
  change (↑(NNReal.sqrt (HaarModulus.closedNormalizerCharacter _ hc
    ⟨(leviEquiv D m).val, hn (leviEquiv D m).property⟩ : ℝ≥0)) : ℂ) = _
  rw [← hr]
  simp

private theorem halfOnParabolic (q : pointImage D.L.incl) :
    (HaarModulus.closedHalfCharacter _ (radicalClosed D) _ (decomp D).le_normalizer q : ℂ) =
      (D.L.chart.root ((leviEquiv D).symm ((decomp D).projection q)) : ℂ) /
      (D.L.chart.root 1 : ℂ) := by
  rw [closedHalfCharacter_eq_comp_projection (decomp D) (radicalClosed D)
    (isUnimodularModulus_pointImage_radical D.L.incl D.L.radical D.L.parabolic.isClosedSubgroup
      D.L.unipotent.1), MonoidHom.comp_apply]
  simpa only [ContinuousMulEquiv.apply_symm_apply] using halfOnLevi D D.L.range
    (radicalClosed D) (decomp D).levi_le_normalizer ((leviEquiv D).symm ((decomp D).projection q))
end Modulus

open InducedSections in
private theorem ev_left (v : V) (m : rationalPoints N.G) (u : D.L.chart.U) (y : G₀) :
    ev a v (D.L.chart.i m * u.val * y) = ((D.L.chart.root m : ℂ) / (D.L.chart.root 1 : ℂ)) •
      π.representation m (ev a v y) := by
  let b := leviEquiv D m
  let c : pointImage (D.L.radical ≫ D.L.incl) := ⟨u.val, by
    change u.val ∈ (rationalPoints.map (D.L.radical ≫ D.L.incl)).range
    rw [← D.L.range]; exact u.property⟩
  let p : P₀ := ⟨b.val, (decomp D).levi_le b.property⟩ *
    (⟨c.val, (decomp D).unipotent_le c.property⟩ : P₀)
  have hm : (leviEquiv D).symm ((decomp D).projection p) = m := by
    unfold p; rw [map_mul, (decomp D).projection_levi, (decomp D).projection_unipotent,
      mul_one, ContinuousMulEquiv.symm_apply_apply]
  rw [show D.L.chart.i m * u.val = p.val from congrArg (· * u.val) (D.L.points m)]
  refine Eq.trans ((a.E v).val.val.property p y) ?_
  change (HaarModulus.closedHalfCharacter _ (radicalClosed D) _ (decomp D).le_normalizer p : ℂ) •
    π.representation ((leviEquiv D).symm ((decomp D).projection p)) (ev a v y) = _
  rw [halfOnParabolic, hm]

private theorem ev_shift (hb : Origin a A B) (v : V) (x : G₀) :
    ev a (shift C B ρ v) (move C D x) = ((M.D.ω x : ℂ) * (D.L.chart.root 1 : ℂ)) • A (ev a v x) := by
  rw [shift, LinearMap.comp_apply, ev_act, move_apply, inv_mul_cancel_right, hb]

private theorem support_shift (hb : Origin a A B) (s t : Set I₀) (h : Set.MapsTo (turn C D) s t)
    (v : V) (hv : v ∈ (support C a s).toSubmodule) :
    shift C B ρ v ∈ (support C a t).toSubmodule := by
  intro y hy
  obtain ⟨x,rfl⟩ := (move C D).surjective y
  exact h (x := d₀ x) (hv x (fun e => hy (by rw [ev_shift C a hb, e, map_zero, smul_zero])))

private theorem tiny_map (i : I₀) : Set.MapsTo (turn C D) (tiny C D i) (tiny C D (turn C D i)) := by
  rw [← turnTiny]; exact Set.mapsTo_image _ _

private theorem stable [LinearOrder I₀] (i : I₀) (hi : Fixed C D i) (hle : cellsOpen C D (Set.Iic i)) :
    Set.MapsTo (turn C D) (tiny C D i) (tiny C D i) ∧
    Set.MapsTo (turn C D) (tiny C D i ∩ Set.Iio i) (tiny C D i ∩ Set.Iio i) := by
  have he := (fixed_iff C D i).mp hi
  have ht := tiny_map C i
  rw [he] at ht
  refine ⟨ht, fun k hk => ⟨ht hk.1, lt_of_le_of_ne
    (tinySub C D i hle (Set.mem_Iic.mpr le_rfl) (ht hk.1)) ?_⟩⟩
  exact fun h => (ne_of_lt hk.2) ((turn_bij C D).1 (h.trans he.symm))

private def part (n : Normal C ρ B) (s : Set I₀) : Subrepresentation n.σ where
  toSubmodule := imageS C a s
  apply_mem_toSubmodule := by
    rintro m _ ⟨v,hv,rfl⟩
    rw [n.act]
    apply Submodule.smul_mem
    refine ⟨ρ (C.L.chart.i m) v, ?_, rfl⟩
    rw [C.L.points]
    exact (support C a s).apply_mem_toSubmodule (leviToParabolicPoints C.L.incl C.L.levi m) hv

private theorem image_shift (hb : Origin a A B) (n : Normal C ρ B)
    {s t : Set I₀} (h : Set.MapsTo (turn C D) s t) (w : W₀) (hw : w ∈ imageS C a s) :
    n.b w ∈ imageS C a t := by
  obtain ⟨v,hv,rfl⟩ := hw
  rw [n.twist]
  exact Submodule.smul_mem _ _ ⟨_, support_shift C a hb s t h v hv, rfl⟩

private abbrev shifted (B : Module.End ℂ V) (s : Set I₀) (h : ∀ v ∈ (support C a s).toSubmodule,
    shift C B ρ v ∈ (support C a s).toSubmodule) : Module.End ℂ (support C a s).toSubmodule :=
  (shift C B ρ).restrict h

private theorem sectionTwist [LinearOrder I₀] (hb : Origin a A B) (i : I₀) (hi : Fixed C D i)
    (hle : cellsOpen C D (Set.Iic i)) (x : G₀)
    (R : (support C a (tiny C D i)).toRepresentation.IntertwiningMap (action C D x π))
    (hs : Function.Surjective R) (he : ∀ v q, value C D x π (R v) q = ev a v.val (x*q.val))
    (hk : ∀ v, R v = 0 ↔ v.val ∈ (support C a (tiny C D i ∩ Set.Iio i)).toSubmodule) :
    ∃ T, AtOrigin C D x π A T ∧ ∀ v, T (R v) = R (shifted C a B _
      (support_shift C a hb _ _ (stable C i hi hle).1) v) := by
  let b := shifted C a B _ (support_shift C a hb _ _ (stable C i hi hle).1)
  have h (v) (hv : R v = 0) : (R.toLinearMap.comp b) v = 0 :=
    (hk (b v)).mpr (support_shift C a hb _ _ (stable C i hi hle).2 v.val ((hk v).mp hv))
  have hf := factorMap R.toLinearMap (R.toLinearMap.comp b) h
  let T := hf.choose
  have ht (v) : T (R v) = R (b v) := hf.choose_spec v
  refine ⟨T, ?_, ht⟩
  intro w q m u q' hw
  obtain ⟨v,rfl⟩ := hs w
  rw [ht,he,he]
  change ev a (ρ C.L.z (B v.val)) (x * q.val) = _
  rw [ev_act, hw, mul_assoc (D.L.chart.i m * u.val), ev_left, hb, map_smul, smul_smul]
  have hr : (D.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (D.L.chart.positive 1).ne'
  congr 1
  field_simp

section Traces
variable {X Z : Type u} [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]

private def block (j : Z →ₗ[ℂ] X) (p : X →ₗ[ℂ] Z) (T : finiteRankEnd X) : finiteRankEnd Z :=
  ⟨(p ∘ₗ T.val) ∘ₗ j, (T.property.comp_left p).comp_right j⟩

private def testOp (σ : Representation ℂ (rationalPoints L.G) X) (hσ : IsAdmissible σ)
    (b : Module.End ℂ X) (f : Tests L) : finiteRankEnd X :=
  ⟨(Character.finiteRankIntegratedAction L.D.dg σ hσ f).val.comp b,
    (Character.finiteRankIntegratedAction L.D.dg σ hσ f).property.comp_right b⟩

/-- Compute a diagonal trace using the twisted action on a stable subquotient.
Only the restriction of the projection to the subrepresentation needs to intertwine. -/
private theorem twistedBlock (σ : Representation ℂ (rationalPoints L.G) X) (hσ : IsAdmissible σ)
    (b : Module.End ℂ X)
    (hb : ∀ m w, σ (rationalPoints.mapEquiv L.α m) (b w) = (L.D.ω m : ℂ) • b (σ m w))
    (S K : Subrepresentation σ) (j : Z →ₗ[ℂ] X) (p : X →ₗ[ℂ] Z)
    (hj : ∀ y, j y ∈ S.toSubmodule) (hpj : ∀ y, p (j y) = y)
    (hker : ∀ v ∈ S.toSubmodule, p v = 0 → v ∈ K.toSubmodule)
    (hzero : ∀ v ∈ K.toSubmodule, p v = 0)
    (hs : ∀ v ∈ S.toSubmodule, b v ∈ S.toSubmodule)
    (hk : ∀ v ∈ K.toSubmodule, b v ∈ K.toSubmodule) :
    ∃ (τ : Representation ℂ (rationalPoints L.G) Z) (hτ : IsAdmissible τ) (d : Module.End ℂ Z),
      (∀ m v, v ∈ S.toSubmodule → τ m (p v) = p (σ m v)) ∧
      (∀ v ∈ S.toSubmodule, d (p v) = p (b v)) ∧
      (∀ m w, τ (rationalPoints.mapEquiv L.α m) (d w) = (L.D.ω m : ℂ) • d (τ m w)) ∧
      ∀ f, FiniteRankEnd.trace (block j p (testOp σ hσ b f)) =
        BaseChange.twistedDistribution L.D.dg τ hτ d f := by
  obtain ⟨τ,hτ,hact,hint⟩ := quotientAction L.D.dg hσ S p j hj hpj
    (fun m v hv hz => hzero _ (K.apply_mem_toSubmodule m (hker v hv hz)))
  let d := p ∘ₗ b ∘ₗ j
  have hd (v) (hv : v ∈ S.toSubmodule) : d (p v) = p (b v) := by
    have e := hzero _ (hk _ (hker (j (p v) - v) (S.toSubmodule.sub_mem (hj _) hv)
      (by rw [map_sub,hpj,sub_self])))
    rw [map_sub,map_sub,sub_eq_zero] at e
    exact e
  refine ⟨τ,hτ,d,hact,hd,?_,?_⟩
  · intro m w
    rw [← hpj w, hd _ (hj w), hact _ _ (hs _ (hj w)), hact _ _ (hj w),
      hd _ (S.apply_mem_toSubmodule _ (hj w)), hb, map_smul]
  · intro f
    rw [BaseChange.twistedDistribution_apply]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun w => hint f _ (hs _ (hj w))

private theorem trSum {I : Type} [Fintype I] (P : I → Prop) [Fintype {i // P i}]
    {Z : I → Type u} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
    (j : ∀ i, Z i →ₗ[ℂ] X) (p : ∀ i, X →ₗ[ℂ] Z i)
    (hs : (∑ i, j i ∘ₗ p i) = LinearMap.id) (T : finiteRankEnd X)
    (h : ∀ i, ¬P i → ∀ w, p i (T.val (j i w)) = 0) :
    FiniteRankEnd.trace T = ∑ i : {i // P i}, FiniteRankEnd.trace (block (j i) (p i) T) := by
  rw [FiniteRankEnd.trace_eq_sum_of_resolution j p hs]
  let g := fun i => FiniteRankEnd.trace (block (j i) (p i) T)
  change ∑ i, g i = ∑ i : {i // P i}, g i.val
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp : ∀ i, i ∈ Finset.univ.filter P ↔ P i) g]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro i hi hn
  have he : block (j i) (p i) T = 0 := Subtype.ext (LinearMap.ext (h i fun e => hn
    (Finset.mem_filter.mpr ⟨hi,e⟩)))
  exact (congrArg FiniteRankEnd.trace he).trans (map_zero _)
end Traces

set_option backward.isDefEq.respectTransparency.types true in
private theorem fixedTrace [LinearOrder I₀] (hb : Origin a A B) (n : Normal C ρ B)
    (i : I₀) (hi : Fixed C D i) (hle : cellsOpen C D (Set.Iic i)) (x : G₀)
    (j : Y₀ x π →ₗ[ℂ] W₀) (p : W₀ →ₗ[ℂ] Y₀ x π)
    (hj : ∀ y, j y ∈ imageS C a (tiny C D i)) (hpj : ∀ y, p (j y) = y)
    (hker : ∀ w ∈ imageS C a (tiny C D i), p w = 0 → w ∈ imageS C a (tiny C D i ∩ Set.Iio i))
    (hzero : ∀ w ∈ imageS C a (tiny C D i ∩ Set.Iio i), p w = 0)
    (R : (support C a (tiny C D i)).toRepresentation.IntertwiningMap (action C D x π))
    (hs : Function.Surjective R) (he : ∀ v q, value C D x π (R v) q = ev a v.val (x*q.val))
    (hk : ∀ v, R v = 0 ↔ v.val ∈ (support C a (tiny C D i ∩ Set.Iio i)).toSubmodule)
    (hp : ∀ v : (support C a (tiny C D i)).toSubmodule, p (q₀ v.val) = q₁ x π (R v)) :
    ∃ t, OrbitTrace C D x π A t ∧ ∀ f,
      FiniteRankEnd.trace (block j p (testOp n.σ n.adm n.b f)) = t f := by
  have hst := stable C i hi hle
  let S := part C a n (tiny C D i)
  let K := part C a n (tiny C D i ∩ Set.Iio i)
  have hq := twistedBlock n.σ n.adm n.b n.prop S K j p hj hpj hker hzero
    (image_shift C a hb n hst.1) (image_shift C a hb n hst.2)
  let τ := hq.choose
  have ha : IsAdmissible τ := hq.choose_spec.choose
  let d := hq.choose_spec.choose_spec.choose
  have hd := hq.choose_spec.choose_spec.choose_spec
  have ht := sectionTwist C a hb i hi hle x R hs he hk
  let T := ht.choose
  refine ⟨BaseChange.twistedDistribution L.D.dg τ ha d, ⟨T,τ,ha,d,ht.choose_spec.1,
    ?_,?_,hd.2.2.1,rfl⟩,hd.2.2.2⟩
  · intro m
    refine hs.forall.mpr ?_
    intro w
    let g := leviToParabolicPoints C.L.incl C.L.levi m
    let w' := (support C a (tiny C D i)).toRepresentation g w
    let c := (C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ)
    have hw : q₀ w.val ∈ S.toSubmodule := ⟨w.val,w.property,rfl⟩
    have heq : n.σ m (q₀ w.val) = c • q₀ w'.val := by rw [n.act,C.L.points]; rfl
    exact (congrArg (τ m) (hp w).symm).trans ((hd.1 m _ hw).trans
      ((congrArg p heq).trans ((map_smul p c (q₀ w'.val)).trans
        (congrArg (c • ·) ((hp w').trans (congrArg (q₁ x π) (R.isIntertwining _ _ g w)))))))
  · refine hs.forall.mpr ?_
    intro w
    let c := (C.L.chart.root 1 : ℂ)⁻¹
    let w' := shifted C a B _ (support_shift C a hb _ _ hst.1) w
    have hw : q₀ w.val ∈ S.toSubmodule := ⟨w.val,w.property,rfl⟩
    have heq : n.b (q₀ w.val) = c • q₀ w'.val := n.twist w.val
    exact (congrArg d (hp w).symm).trans ((hd.2.1 _ hw).trans
      ((congrArg p heq).trans ((map_smul p c (q₀ w'.val)).trans
        (congrArg (c • ·) ((hp w').trans (congrArg (q₁ x π) (ht.choose_spec.2 w).symm))))))

private theorem offDiagonal [LinearOrder I₀] (hb : Origin a A B) (n : Normal C ρ B)
    (ho : ∀ i, cellsOpen C D (Set.Iic i)) (i : I₀) (hi : ¬Fixed C D i) (x : G₀)
    (j : Y₀ x π →ₗ[ℂ] W₀) (p : W₀ →ₗ[ℂ] Y₀ x π)
    (hj : ∀ y, j y ∈ imageS C a (tiny C D i))
    (hp : ∀ s, cellsOpen C D s → i ∉ s → ∀ w ∈ imageS C a s, p w = 0)
    (f : Tests L) (y : Y₀ x π) : p ((testOp n.σ n.adm n.b f).val (j y)) = 0 := by
  apply hp _ (tinyOpen C D (turn C D i)) (moved C D ho i hi)
  exact integrated_mem L.D.dg n.adm (part C a n (tiny C D (turn C D i))) f _
    (image_shift C a hb n (tiny_map C i) _ (hj y))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2400000 in
private theorem assemble [LinearOrder I₀] [Fintype I₀] [Fintype {i // Fixed C D i}]
    (hb : Origin a A B) (n : Normal C ρ B) (hρ : IsSmooth ρ)
    (hlt : ∀ i, cellsOpen C D (Set.Iio i)) (hle : ∀ i, cellsOpen C D (Set.Iic i))
    (x : I₀ → G₀) (hx : ∀ i, d₀ (x i) = i) :
    ∃ t : {i // Fixed C D i} → Dist L, IsJacquetTrace C ρ B (∑ i, t i) ∧
      ∀ i, OrbitTrace C D (x i.val) π A (t i) := by
  have hc (i) := coordinates C a hρ i (x i) (hx i) (hlt i) (hle i)
  let j := fun i => (hc i).choose
  let r := fun i => (hc i).choose_spec.choose
  have hr (i) := (hc i).choose_spec.choose_spec
  have hu : cellsOpen C D Set.univ := by unfold cellsOpen; rw [Set.preimage_univ]; exact isOpen_univ
  have hp := splitSupports (cellsOpen C D) (imageS C a) hu hlt (interOpen C D)
    (image_mono C a) (image_empty C a) (image_full C a) j r (fun i => (hr i).1)
    (fun i => (hr i).2.1) (fun i => (hr i).2.2.1) (fun i => (hr i).2.2.2.1)
  let p := hp.choose
  have hsum : (∑ i, j i ∘ₗ p i) = LinearMap.id := hp.choose_spec.1
  have hj (i) (y) : j i y ∈ imageS C a (tiny C D i) :=
    (hr i).1 _ (tinyOpen C D i) (selfTiny C D i) y
  have ht (i) : tiny C D i ⊆ Set.Iic i := tinySub C D i (hle i) (Set.mem_Iic.mpr le_rfl)
  have he (i) (w) (hw : w ∈ imageS C a (tiny C D i)) : p i w = r i w :=
    hp.choose_spec.2.2 i w (image_mono C a (ht i) hw)
  have hfix (i : I₀) (hi : Fixed C D i) : ∃ t, OrbitTrace C D (x i) π A t ∧
      ∀ f, FiniteRankEnd.trace (block (j i) (p i) (testOp n.σ n.adm n.b f)) = t f := by
    have hR := (hr i).2.2.2.2
    have hspec := hR.choose_spec
    refine fixedTrace C a hb n i hi (hle i) (x i) (j i) (p i) (hj i)
      (fun y => (he i _ (hj i y)).trans ((hr i).2.1 y)) ?_ ?_ hR.choose hspec.1 hspec.2.1
      hspec.2.2.1 ?_
    · exact fun w hw hz => (hr i).2.2.2.1 _ (tinyOpen C D i) (ht i) (selfTiny C D i) w hw
        ((he i w hw).symm.trans hz)
    · exact fun w hw => hp.choose_spec.2.1 i _ (hlt i) (lt_irrefl i) w
        (image_mono C a Set.inter_subset_right hw)
    · exact fun v => (he i _ ⟨v.val,v.property,rfl⟩).trans (hspec.2.2.2 v)
  let t := fun i : {i // Fixed C D i} => (hfix i.val i.property).choose
  refine ⟨t, ⟨n.σ,n.adm,n.b,n.act,n.twist,?_⟩,fun i => (hfix i.val i.property).choose_spec.1⟩
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  symm
  refine (trSum (Fixed C D) j p hsum (testOp n.σ n.adm n.b f) ?_).trans ?_
  · exact fun i hi => offDiagonal C a hb n hle i hi (x i) (j i) (p i) (hj i)
      (hp.choose_spec.2.1 i) f
  · exact Finset.sum_congr rfl fun i _ => (hfix i.val i.property).choose_spec.2 f

/-- Only the fixed cells contribute to the normalized twisted Jacquet trace. -/
theorem expansion : Expansion.{u} := by
  intro F _ _ _ _ _ M L N _ C D π A _ hπ _ V _ _ ρ B hρ hm _ z hz
  obtain ⟨E,he,ht⟩ := hm
  let a : Picture D π ρ := ⟨E,he⟩
  have hb : Origin a A B := fun v y => ht v _ y rfl
  obtain ⟨n⟩ := normal C a hπ hρ hb
  obtain ⟨ord,hlt,hle⟩ := orderCells C D
  let := ord
  let := finiteCells C D
  let := Fintype.ofFinite (Cosets C D)
  let x := fun i : Cosets C D => if h : Fixed C D i then z ⟨i,h⟩ else Quotient.out i
  have hx (i) : project C D (x i) = i := by
    unfold x
    split
    · exact hz _
    · exact Quotient.out_eq i
  have hh := assemble C a hb n hρ.1 hlt hle x hx
  refine ⟨hh.choose,hh.choose_spec.1,fun i => ?_⟩
  have h := hh.choose_spec.2 i
  rwa [show x i.val = z i from dite_eq_left i.property] at h

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
