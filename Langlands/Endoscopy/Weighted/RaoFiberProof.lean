import Langlands.BruhatTits.RationalPoints.DynamicSmoothAnnihilation
import Langlands.Endoscopy.Weighted.RaoFiber
import Langlands.Endoscopy.Weighted.RaoCoverProof
import Langlands.Endoscopy.Weighted.FaceExpansionProof
import Langlands.Endoscopy.Weighted.ParabolicIntegralProof
import Langlands.Endoscopy.Weighted.InnerOrbitProof
import Langlands.Endoscopy.Weighted.FaceSectionsProof
import Langlands.Endoscopy.Weighted.IwasawaFiberProof

/-! # Centralizer fibers from face data independent of the representative -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal Pointwise

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

attribute [local instance] twistedHeightTopology radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t e v y w z r u₁ v₁

/-- For a fixed representative `g`, a
face `Q`, a selected centralizer face `V` and a coefficient `f`, the face
data of `RaoFace`, with the test of `W₀` replaced by the compact average of
the translated test against `f` of the coarse height, give a moving orbit
on the centralizer satisfying `IwasawaPiece`. -/
theorem iwasawaPiece_of_raoCover (cover : RaoCoverStatement.{t,e,w,z,u₁,v₁}) :
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine D.X.left] [IsAffine MD.X.left] [IsTopologicalGroup (rationalPoints G)]
    [IsTopologicalGroup (rationalPoints D)] [BorelSpace (rationalPoints D)]
    [SecondCountableTopology (rationalPoints D)] [LocallyCompactSpace (rationalPoints D)]
    [T2Space (rationalPoints D)] {X : Type v} [TopologicalSpace X] [T2Space X]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E} (C : CentralizerHeightData B U M R' b BD UD MD R a)
    {Z : Subgroup (rationalPoints G)} {A : Subgroup (rationalPoints D)}
    (P : MovingOrbit F I B Z) (g : rationalPoints G) (incl : Y → X),
    B.IsTopological → Continuous C.j → Topology.IsClosedEmbedding incl →
    (∀ x y, incl (BD.conj x y) = B.conj (C.j x) (incl y)) →
    P.f = U.test B → (∀ k ∈ U.K, P.ω k = 1) → A ≤ C.centralizer.embedM.range →
    IsRootSet R → IsLeviSpace R a → (∀ x, IsPositiveOrthogonalSet R a (-C.centralizer.height x)) →
    ∀ (Q V : Finset E), V ∈ faces R a → ∀ (f : E → ℂ) (Ω : Type) [Fintype Ω] (α : Ω → E)
      (t : Torus F I → Ω → ℝ) {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left]
      (T : TwistedHeightData B U L R' (faceSpace R' b Q)), CoarseIwasawa C.twisted Q T →
    ∀ {N : Type w} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N]
      [BorelSpace N] [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      {Y₀ : Type z} [TopologicalSpace Y₀] [T2Space Y₀]
      {B₀ : TwistedSpace N Y₀} {A₀ : Subgroup N} (J : ParabolicMeasures BD B₀ A₀ A)
      {H : Subgroup N} (le : A₀ ≤ H) (W₀ : MovingOrbit F I B₀ H),
    let ω := P.ω.comp C.j
    let φ := fun y => P.f (B.conj g (incl y))
    let c := fun k : J.P.K => f (T.height (C.j k.val * g) Q : E)
    J.P.U ≤ ω.ker → J.P.K ≤ UD.K → W₀.f = J.compactConstant ω c φ →
    W₀.ω = ω.comp J.P.i.toMonoidHom → Dense (positions F S) →
    (∀ x, ‖(P.ω x : ℂ)‖ = 1) →
    ∀ {M₁ : Type u₁} [Group M₁] [TopologicalSpace M₁] [IsTopologicalGroup M₁]
      [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] [LocallyCompactSpace M₁]
      [SecondCountableTopology M₁] {Y₁ : Type v₁} [TopologicalSpace Y₁] [T2Space Y₁]
      {B₁ : TwistedSpace M₁ Y₁} {A₁ : Subgroup M₁} {δ : Torus F I → ℝ≥0}
      (U₁ : ParabolicMotion B₀ B₁ A₁ H (𝓝[positions F S] 1) δ)
      [U₁.D.dm.IsMulRightInvariant] (ν : OrbitMeasure U₁.D.dg A₀),
    ν.ν = J.l.ν → Components le ν U₁.D.r →
    (∀ᶠ b in 𝓝[positions F S] 1, U₁.D.P.j (U₁.p b) = W₀.p b) →
    RaoGeometry.{t,e,w,z,u₁,v₁} U₁ W₀ →
    (∀ (l : N) (n : J.P.U),
      (∃ u ∈ T.N Q, ∃ r, C.j (J.P.i l * n.val) = u * T.embedM r) ∧
      ∀ B' ∈ parabolics R a, V ⊆ B' → J.P.i l * n.val * (J.P.i l)⁻¹ ∈ C.centralizer.N B') →
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = incl (J.P.j (W₀.p h)) ∧
      LeviControl.{t,y,t,t,r} BD C.centralizer.embedM.range A J.r.ν ω (J.P.j (W₀.p h)) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ P.δ h = W₀.δ h * (u : ℂ)) ∧
      ∀ l, W₀.v h l = retainedWeight R a (C.centralizer.height (J.P.i l)) α (t h) V) →
    ∃ W : MovingOrbit F I BD A, IwasawaPiece.{t,max w u₁,e,v,y,w,z} S P C g J.r.ν Q V f α t W := by
  intro F _ _ _ _ _ I _ S G M D MD _ _ _ _ _ _ _ _ _ _ X _ _ Y _ _ B U BD UD E _ _ _ R' R b a C
    Z A P g incl hB hj hcl hconj ht hk hA hR ha hpos Q V hV f Ω _ α t L _ T hT N _ _ _ _ _ _ _ _
    Y₀ _ _ B₀ A₀ J H le W₀ ω φ c hu hk' hf hw hd unit M₁ _ _ _ _ _ _ _ _ Y₁ _ _ B₁ A₁ δ U₁ _ ν
    hν hcompν hp geo hcomp hnear
  -- Right invariance by the open level gives local constancy.
  have hr : ∀ x : rationalPoints G, ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U.K := by
    intro x
    exact (continuous_const.mul continuous_id).continuousAt.eventually
      (U.isOpen.eventually_mem (show x⁻¹ * x ∈ U.K by simp))
  have hlc : IsLocallyConstant P.ω := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [hr x] with y hy
    have he := hk _ hy
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he.symm
  have hwt : IsLocallyConstant ω := hlc.comp_continuous hj
  have hc : Continuous c := by
    have hht : IsLocallyConstant T.height := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
      filter_upwards [hr x] with y hy
      simpa only [mul_inv_cancel_left] using T.height_right x hy
    exact ((hht.comp_continuous ((hj.comp continuous_subtype_val).mul
      (continuous_const (y := g)))).comp (fun h => f (h Q : E))).continuous
  -- The translated test restricted to the centralizer is Schwartz–Bruhat.
  let map : X ≃ₜ X := {
    toFun := B.conj g
    invFun := B.conj g⁻¹
    left_inv := ParabolicChart.conj_inv_conj B g
    right_inv := fun x => by rw [← B.conj_mul, inv_mul_cancel, ParabolicChart.conj_one]
    continuous_toFun :=
      (ParabolicChart.continuous_conj B hB).comp (continuous_const.prodMk continuous_id)
    continuous_invFun :=
      (ParabolicChart.continuous_conj B hB).comp (continuous_const.prodMk continuous_id) }
  have emb : IsClosedEmbedding (fun y => B.conj g (incl y)) := map.isClosedEmbedding.comp hcl
  have ht' : IsLocallyConstant P.f ∧ HasCompactSupport P.f := by
    rw [ht]
    let L := (fun k => B.left k U.origin) '' (U.K : Set (rationalPoints G))
    have hL : IsCompact L := U.isCompact.image (B.chartHomeomorph hB U.origin).continuous
    have ho : IsClopen L := ⟨hL.isClosed, hB.open_left U.origin _ U.isOpen⟩
    exact ⟨(LocallyConstant.indicator (LocallyConstant.const X (1 : ℂ)) ho).isLocallyConstant,
      HasCompactSupport.intro' hL ho.isClosed (fun x hx => Set.indicator_of_notMem hx _)⟩
  let test : SchwartzBruhat Y :=
    ⟨φ, ht'.1.comp_continuous emb.continuous, ht'.2.comp_isClosedEmbedding emb⟩
  -- Its compact average is a Schwartz–Bruhat test on the Levi.
  have htest : IsLocallyConstant W₀.f ∧ HasCompactSupport W₀.f := by
    rw [hf]
    exact (parabolicIntegral J ω (hwt.comp (fun z => (z : ℂ))).continuous c hc test).1
  have hwt' : IsLocallyConstant W₀.ω := by
    rw [hw]
    exact hwt.comp_continuous J.P.i.continuous
  have unit' : ∀ x, ‖(W₀.ω x : ℂ)‖ = 1 := by
    rw [hw]
    exact fun x => unit _
  -- The Levi character is trivial on the inner radical.
  have hker : U₁.D.P.U ≤ W₀.ω.ker := by
    obtain ⟨R₁, _, j, _, _, cl, radical, _⟩ := geo
    rw [radical, Subgroup.map_le_iff_le_comap]
    exact Langlands.BruhatTits.RationalPoints.unipotentPoints_le_openKernel R₁.χ (W₀.ω.comp j)
      ((hwt'.comp_continuous cl.continuous).isOpen_fiber 1)
  have hcov := cover U₁ W₀ hcompν hd hp hker hwt' unit' htest.1 htest.2 geo
  rw [hν] at hcov
  -- Every element of the centralizer is a product of Levi, radical and compact factors.
  have hdecomp : ∀ x, ∃ (l : N) (n : J.P.U) (k : J.P.K), x = J.P.i l * (n.val * k.val) := by
    let y := W₀.p 1
    let V₀ := Set.range (fun z : Y₀ × J.P.U => BD.right (J.P.j z.1) z.2.val)
    let V := BD.right (J.P.j y) ⁻¹' V₀
    have hc₀ : IsClosed V := J.P.product.isClosed_range.preimage
      (J.P.ambient.continuous_right.comp (continuous_const.prodMk continuous_id))
    let S₀ := V * (J.P.K : Set (rationalPoints D))
    have hcl₀ : IsClosed S₀ := hc₀.mul_right_of_isCompact J.P.compact
    have hmem : ∀ (l : N) (n : J.P.U) (k : J.P.K), J.P.i l * (n.val * k.val) ∈ S₀ := by
      intro l n k
      refine ⟨J.P.i l * n.val, ?_, k.val, k.property, mul_assoc _ _ _⟩
      exact ⟨(B₀.right y l, n), by simp only [J.P.right, BD.right_mul]⟩
    intro x
    have hx : x ∈ S₀ := by
      by_contra hn
      have hpos := hcl₀.isOpen_compl.measure_pos J.dg ⟨x, hn⟩
      have hmeas : Measurable (fun q : N × (J.P.U × J.P.K) => J.P.i q.1 * J.P.uk q.2) := by
        unfold ParabolicChart.uk
        exact (J.P.i.continuous.measurable.comp measurable_fst).mul
          ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).mul
            (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
      have hempty : (fun q : N × (J.P.U × J.P.K) => J.P.i q.1 * J.P.uk q.2) ⁻¹' S₀ᶜ = ∅ :=
        Set.eq_empty_of_forall_notMem (fun z hz => hz (hmem z.1 z.2.1 z.2.2))
      rw [J.iwasawa, Measure.map_apply hmeas hcl₀.measurableSet.compl, hempty,
        measure_empty] at hpos
      exact (lt_irrefl _) hpos
    obtain ⟨v, hv, k, hk, rfl⟩ := hx
    obtain ⟨⟨y', n⟩, he⟩ := hv
    obtain ⟨l, rfl⟩ := (B₀.right_bijective y).2 y'
    have he' : J.P.i l * n.val = v := (BD.right_bijective (J.P.j y)).1 (by
      rw [BD.right_mul, ← J.P.right]; exact he)
    exact ⟨l, n, ⟨k, hk⟩, by rw [← mul_assoc, he']⟩
  obtain ⟨W, _, _, _, _, _, hw'⟩ := (innerOrbit.{t,max w u₁,e,v,y,w,z,r}).2 F I S C P g incl
    hB hj hcl hconj ht hk hA hR ha hpos Q V hV f Ω α t T hT J (W₀.restrict le) hu hk' hf hw hcov
    hdecomp hcomp hnear
  exact ⟨W, hw'⟩

/-- The finite cover of the moving orbit gives the fiber expansion via
the separated height coefficients of `faceExpansion`. -/
theorem raoFiber_of_raoCover (cover : RaoCoverStatement.{t,e,w,z,u₁,v₁}) :
    RaoFiberStatement.{t,e,v,y,w,z,r,u₁,v₁} := by
  intro F _ _ _ _ _ I _ S G M D MD _ _ _ _ _ _ _ _ _ _ X _ _ Y _ _ B U BD UD E _ _ _ R' R b a C
    Z H A P j incl σ hj hB hcl hconj ht hk hA unit hd hR' hb hR ha hba hpos' hpos
    D₀ Ω _ β α c proj t hweight hfaces g
  have hc : Continuous C.j := by
    have eq : (fun x => (j x).val) = C.j := funext hj
    rw [← eq]
    exact continuous_subtype_val.comp j.continuous
  obtain ⟨f, hf⟩ := faceExpansion.2 E R' b hR' hb
  refine iwasawaFiber.{t,max w u₁,e,v,y,w,z} F I S C hR' hb hR ha hba D₀ f hf Ω β α c proj t P
    j hj g σ (fun x => ⟨hpos' _, hpos' _, hpos x⟩) ?_ ?_
  · filter_upwards [hweight] with h hh using fun x => hh _
  intro Q hQ J₀ hJ₀
  have hV := ((faceSections E R' R b a hR' hb hR ha hba).2 D₀ Q hQ J₀ hJ₀).1
  obtain ⟨L, _, T, N, _, _, _, _, _, _, _, _, Y₀, _, _, B₀, A₀, J, H₀, le, W₀, hT, hσ, hu, hk',
    hw, ⟨M₁, _, _, _, _, _, _, _, _, Y₁, _, _, B₁, A₁, δ, U₁, ν, _, hν, ⟨hcompν⟩, hp, geo⟩,
    hcomp, hnear⟩ := hfaces Q hQ J₀ hJ₀
  let ω := P.ω.comp C.j
  let φ := fun y => P.f (B.conj g (incl y))
  let c₀ := fun k : J.P.K => f Q (T.height (C.j k.val * g) Q : E)
  let W' : MovingOrbit F I B₀ H₀ := { W₀ with f := J.compactConstant ω c₀ φ }
  rw [hσ]
  exact iwasawaPiece_of_raoCover cover F I S C P g incl hB hc hcl hconj ht hk hA hR ha hpos
    Q _ hV (f Q) Ω α t T hT J le W' hu hk' rfl hw hd unit U₁ ν hν hcompν hp geo hcomp hnear

/-- The same Rao and Levi data on each face give an eventual parabolic expansion
of the centralizer fiber for every outer representative. -/
theorem raoFiber : RaoFiberStatement.{t,e,v,y,w,z,r,u₁,v₁} :=
  raoFiber_of_raoCover raoCover

end Langlands.Endoscopy.Weighted.Unramified
