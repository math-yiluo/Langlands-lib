import Langlands.Endoscopy.Weighted.InnerOrbit
import Langlands.Endoscopy.Weighted.LeviControlProof
import Langlands.Endoscopy.Weighted.RootWeightProof
import Langlands.Endoscopy.Weighted.ChamberWeightProof

/-! # Construction of the orbit on the centralizer: proof -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance] twistedHeightTopology radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y w z r

theorem retainedTranslation : RetainedTranslationStatement.{e} := by
  intro E _ _ _ R a hR ha V hV H H' hH hH' hd Ω _ α t
  classical
  obtain ⟨d, hd⟩ := hd
  have hRV := isRootSet_leviRoots hR hV
  have haV := isLeviSpace_leviRoots_of_mem_faces hR ha hV
  have hα : ∀ i : retained R V α, α i.val ∈ leviRoots R V :=
    fun i => (Finset.mem_filter.mp i.property).2
  have fam : ∀ K : Finset E → a, IsPositiveOrthogonalSet R a (-K) →
      IsFamily (leviRoots R V) a (heightFamily a (modified a (fun S => K (V ∪ S))
        (fun i : retained R V α => α i.val) (fun i => t i.val))) :=
    fun K hK => (rootHull E (leviRoots R V) a hRV haV (fun S => K (V ∪ S))
      (isPositiveOrthogonalSet_face hR hV hK) _ (fun i : retained R V α => α i.val) hα
      (fun i => t i.val)).1
  obtain ⟨⟨Λ, hΛ⟩, hray⟩ := rayFormula E (leviRoots R V) a hRV haV
  unfold retainedWeight
  rw [(hray _ (fam H' hH')).2 Λ hΛ d (modified a (fun S => H (V ∪ S))
      (fun i : retained R V α => α i.val) (fun i => t i.val)) ?_,
    (hray _ (fam H hH)).2 Λ hΛ 0 _ (fun P _ => (zero_add _).symm)]
  intro P hP
  simp only [modified, hd _ (union_mem_parabolics hR hV hP)]
  abel

section Heights

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine D.X.left] [IsAffine MD.X.left]
  {X : Type v} {Y : Type y}
  {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E} {Ω : Type} [Fintype Ω]

/-- The height on a chamber does not change under left multiplication by
an element of the radical of that chamber. -/
theorem twistedHeight_radical_mul {L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine L.X.left] {R : Finset E} {a : Submodule ℝ E}
    (T : TwistedHeightData B U L R a) {P : Finset E} (hP : P ∈ parabolics R a)
    {u : rationalPoints G} (hu : u ∈ T.N P) (x : rationalPoints G) :
    T.height (u * x) P = T.height x P := by
  obtain ⟨n, u', hu', k, hk, rfl⟩ := T.factor P hP x
  rw [← mul_assoc, ← mul_assoc, T.height_eq hP ((T.N P).mul_mem hu hu') n hk,
    T.height_eq hP hu' n hk]

/-- Left multiplication by a Levi element adds its Levi height. -/
theorem twistedHeight_embed_mul {L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine L.X.left] {R : Finset E} {a : Submodule ℝ E}
    (T : TwistedHeightData B U L R a) {P : Finset E} (hP : P ∈ parabolics R a)
    (l : rationalPoints L) (x : rationalPoints G) :
    T.height (T.embedM l * x) P = T.leviHeight l + T.height x P := by
  simpa using T.height_mul hP l x U.K.one_mem

/-- The retained weight at a face only sees the chambers above the face. -/
theorem retainedWeight_congr_face (hR : IsRootSet R) {V : Finset E} (hV : V ∈ faces R a)
    {H H' : Finset E → a} (h : ∀ P ∈ parabolics R a, V ⊆ P → H P = H' P)
    (α : Ω → E) (t : Ω → ℝ) :
    retainedWeight R a H α t V = retainedWeight R a H' α t V := by
  classical
  unfold retainedWeight
  refine twistedWeight_congr fun S hS => ?_
  simp only [modified, h _ (union_mem_parabolics hR hV hS) Finset.subset_union_left]

omit [IsAffine M.X.left] in
/-- Invariance of the inner weight under the centralizer Levi on the left
and under an element of the centralizer level on the right whose image
is conjugate by `g` into the ambient level. -/
theorem innerWeight_levi_mul (C : CentralizerHeightData B U M R' b BD UD MD R a)
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left] {Q : Finset E}
    (T : TwistedHeightData B U L R' (faceSpace R' b Q)) (hT : CoarseIwasawa C.twisted Q T)
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hpos : ∀ x, IsPositiveOrthogonalSet R a (-C.centralizer.height x))
    {V : Finset E} (hV : V ∈ faces R a) (g : rationalPoints G) (f : E → ℂ) (α : Ω → E)
    (t : Ω → ℝ) (r : rationalPoints MD) (x : rationalPoints D) {k : rationalPoints D}
    (hk : k ∈ UD.K) {κ : rationalPoints G} (hκ : κ ∈ U.K) (hkg : C.j k * g = g * κ) :
    innerWeight C T g V f α t (C.centralizer.embedM r * x * k) =
      innerWeight C T g V f α t x := by
  have h1 : retainedWeight R a (C.centralizer.height (C.centralizer.embedM r * x * k)) α t V =
      retainedWeight R a (C.centralizer.height x) α t V :=
    retainedTranslation.{e} E R a hR ha V hV _ _ (hpos x) (hpos _)
      ⟨C.centralizer.leviHeight r, fun P hP => C.centralizer.height_mul hP r x hk⟩ Ω α t
  obtain ⟨l, hl, -⟩ := hT.levi (C.leviMap r)
  have hjx : C.j (C.centralizer.embedM r * x * k) = T.embedM l * C.j x * C.j k := by
    rw [map_mul, map_mul, C.embed, hl]
  have hjg : T.embedM l * C.j x * C.j k * g = T.embedM l * (C.j x * g) * κ := by
    simp only [mul_assoc, hkg]
  have h2 : (T.height (C.j (C.centralizer.embedM r * x * k) * g) Q : E) -
      (T.height (C.j (C.centralizer.embedM r * x * k)) Q : E) =
      (T.height (C.j x * g) Q : E) - (T.height (C.j x) Q : E) := by
    rw [hjx, hjg, T.height_mul hT.chamber l _ hκ, T.height_mul hT.chamber l _ (C.level k hk)]
    push_cast
    abel
  unfold innerWeight
  rw [h1, h2]

omit [IsAffine M.X.left] in
/-- The inner weight at `m n k` in the coordinates of a parabolic chart. -/
theorem innerWeight_factor (C : CentralizerHeightData B U M R' b BD UD MD R a)
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left] {Q : Finset E}
    (T : TwistedHeightData B U L R' (faceSpace R' b Q)) (hT : CoarseIwasawa C.twisted Q T)
    (hR : IsRootSet R) {V : Finset E} (hV : V ∈ faces R a) (g : rationalPoints G)
    (f : E → ℂ) (α : Ω → E) (t : Ω → ℝ) (m n : rationalPoints D) {k : rationalPoints D}
    (hk : k ∈ UD.K) (hmn : ∃ u ∈ T.N Q, ∃ l, C.j (m * n) = u * T.embedM l)
    (hrad : ∀ P ∈ parabolics R a, V ⊆ P → m * n * m⁻¹ ∈ C.centralizer.N P) :
    innerWeight C T g V f α t (m * (n * k)) =
      retainedWeight R a (C.centralizer.height m) α t V * f (T.height (C.j k * g) Q : E) := by
  have h1 : retainedWeight R a (C.centralizer.height (m * (n * k))) α t V =
      retainedWeight R a (C.centralizer.height m) α t V := by
    refine retainedWeight_congr_face hR hV (fun P hP hVP => ?_) α t
    have he : m * (n * k) = (m * n * m⁻¹) * (m * k) := by group
    rw [he, twistedHeight_radical_mul C.centralizer hP (hrad P hP hVP),
      C.centralizer.height_right m hk]
  obtain ⟨u, hu, l, hl⟩ := hmn
  have hj1 : C.j (m * (n * k)) = u * T.embedM l * C.j k := by
    rw [← mul_assoc, map_mul, hl]
  have hj2 : C.j (m * (n * k)) * g = u * (T.embedM l * (C.j k * g)) := by
    rw [hj1]
    simp only [mul_assoc]
  have h2 : (T.height (C.j (m * (n * k)) * g) Q : E) - (T.height (C.j (m * (n * k))) Q : E) =
      (T.height (C.j k * g) Q : E) := by
    rw [hj2, hj1, twistedHeight_radical_mul T hT.chamber hu, twistedHeight_embed_mul T hT.chamber,
      T.height_eq hT.chamber hu l (C.level k hk)]
    push_cast
    abel
  unfold innerWeight
  rw [h1, h2]

end Heights

theorem innerOrbitPiece : InnerOrbitPieceStatement.{t,m,e,v,y,w,z,r} := by
  intro F _ _ _ _ I _ S G M D MD _ _ _ _ _ _ _ _ _ _ X _ _ Y _ _ B U BD UD E _ _ _ R' R b a C
    Z A P g incl hB hj hincl hconj hPf hPω hA hR ha hpos Q V hV f Ω _ α t L _ T hT
    N _ _ _ _ _ _ _ _ Y₀ _ _ B₀ A₀ J W₀ ω φ c hU hK hW₀f hW₀ω hcover hdec hfact hev
  -- the Levi images of the stabilizer
  have hiA : ∀ x : A, J.P.i (J.e.symm x).val = x.val := fun x => by
    rw [← J.he, ContinuousMulEquiv.apply_symm_apply]
  have hpW : ∀ s, A ≤ BD.centralizer ((J.P.j ∘ W₀.p) s) := by
    intro s x hx
    have h0 : B₀.conj (J.e.symm ⟨x, hx⟩).val (W₀.p s) = W₀.p s :=
      W₀.hp s (J.e.symm ⟨x, hx⟩).property
    change BD.conj x (J.P.j (W₀.p s)) = J.P.j (W₀.p s)
    rw [show x = J.P.i (J.e.symm ⟨x, hx⟩).val from (hiA ⟨x, hx⟩).symm, J.P.conj_i, h0]
  have hωW : ∀ x : A, ω x = 1 := by
    intro x
    have h1 := W₀.hω (J.e.symm x)
    rw [hW₀ω] at h1
    rw [← hiA x]
    exact h1
  have hvW : ∀ s, ∀ x : A, ∀ y, innerWeight C T g V f α (t s) (x.val * y) =
      innerWeight C T g V f α (t s) y := by
    rintro s ⟨x, hx⟩ y
    obtain ⟨r, rfl⟩ := MonoidHom.mem_range.mp (hA hx)
    have h := innerWeight_levi_mul C T hT hR ha hpos hV g f α (t s) r y UD.K.one_mem
      U.K.one_mem (by rw [map_one, one_mul, mul_one])
    rwa [mul_one] at h
  -- the restricted test
  have hΨ : Topology.IsClosedEmbedding (fun y => B.conj g (incl y)) :=
    (twistedSpace_isClosedEmbedding_conj hB g).comp hincl
  have hφ : φ = fun y => U.test B (B.conj g (incl y)) := by
    funext y
    exact congrFun hPf _
  let φ' : SchwartzBruhat Y := ⟨φ, show IsLocallyConstant φ ∧ HasCompactSupport φ by
    rw [hφ]
    exact ⟨(isLocallyConstant_twistedUnit_test hB U).comp_continuous hΨ.continuous,
      HasCompactSupport.intro (hΨ.isCompact_preimage (isCompact_twistedUnit_coset hB U))
        fun x hx => Set.indicator_of_notMem (show B.conj g (incl x) ∉
          (fun a => B.left a U.origin) '' (U.K : Set (rationalPoints G)) from hx) _⟩⟩
  -- continuity of the character
  have hPωc : Continuous fun x : rationalPoints G => (P.ω x : ℂ) :=
    continuous_of_rightInvariant_openSubgroup ⟨U.K, U.isOpen⟩ _ fun x k hk => by
      simp only [map_mul, hPω k hk, mul_one]
  have hωc : Continuous fun x => (ω x : ℂ) := hPωc.comp hj
  -- the compact open level
  let κ : rationalPoints D →* rationalPoints G := (MulAut.conj g⁻¹).toMonoidHom.comp C.j
  have hκ : ∀ x, κ x = g⁻¹ * C.j x * g := fun x => by
    simp [κ]
  have hκc : Continuous κ := by
    have he : (κ : rationalPoints D → rationalPoints G) = fun x => g⁻¹ * C.j x * g :=
      funext hκ
    rw [he]
    exact (continuous_const.mul hj).mul continuous_const
  have hκo : IsOpen ((U.K.comap κ : Subgroup (rationalPoints D)) : Set (rationalPoints D)) := by
    rw [Subgroup.coe_comap]
    exact U.isOpen.preimage hκc
  let K₁ : Subgroup (rationalPoints D) := UD.K ⊓ U.K.comap κ
  have hK₁o : IsOpen (K₁ : Set (rationalPoints D)) := by
    rw [Subgroup.coe_inf]
    exact UD.isOpen.inter hκo
  have hK₁c : IsCompact (K₁ : Set (rationalPoints D)) := by
    rw [Subgroup.coe_inf]
    exact UD.isCompact.inter_right (Subgroup.isClosed_of_isOpen _ hκo)
  let K₀ : OpenSubgroup (rationalPoints D) := ⟨K₁, hK₁o⟩
  have hK₀ : ∀ k ∈ K₀, k ∈ UD.K ∧ g⁻¹ * C.j k * g ∈ U.K := by
    intro k hk
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hk
    refine ⟨h1, ?_⟩
    rw [← hκ]
    exact h2
  let W : MovingOrbit F I BD A :=
    { p := J.P.j ∘ W₀.p
      hp := hpW
      ω := ω
      hω := hωW
      f := φ
      v := fun s => innerWeight C T g V f α (t s)
      hv := hvW
      δ := P.δ }
  refine ⟨W, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨L, ‹_›, T, N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Y₀, ‹_›, ‹_›, B₀, A₀, J, W₀,
    φ', ?_⟩
  intro c'
  refine ⟨hT, rfl, rfl, rfl, hωc, hU, hK, hW₀f, hW₀ω, hcover, hdec, hfact, ?_⟩
  filter_upwards [hev] with s hs
  obtain ⟨hps, hLC, hJac, hv0⟩ := hs
  refine ⟨rfl, rfl, hJac, ?_, ?_, ?_⟩
  · refine (leviControl.{t,y,t,t,r} hLC).2 (W.hp s) W.hω φ' (W.v s) (W.hv s) K₀ hK₁c
      (fun k hk => hPω _ (C.level k (hK₀ k hk).1)) ?_ ?_
    · intro k hk y
      obtain ⟨-, hkU⟩ := hK₀ k hk
      change φ (BD.conj k y) = φ y
      rw [hφ]
      have e : C.j k * g = g * (g⁻¹ * C.j k * g) := by group
      simp only
      rw [hconj, ← B.conj_mul, e, B.conj_mul, twistedUnit_test_conj U hkU]
    · rintro ⟨x, hx⟩ y k hk
      obtain ⟨r, rfl⟩ := MonoidHom.mem_range.mp hx
      obtain ⟨hkD, hkU⟩ := hK₀ k hk
      exact innerWeight_levi_mul C T hT hR ha hpos hV g f α (t s) r y hkD hkU (by group)
  · intro x
    change P.f (B.conj g (incl (BD.conj x (J.P.j (W₀.p s))))) = P.f (B.conj (C.j x * g) (P.p s))
    rw [hconj, ← B.conj_mul, hps]
  · intro l n k x _
    refine ⟨?_, hv0 l⟩
    change innerWeight C T g V f α (t s) (J.P.i l * (n.val * k.val)) =
      W₀.v s l * f (T.height (C.j k.val * g) Q : E)
    rw [innerWeight_factor C T hT hR hV g f α (t s) (J.P.i l) n.val (hK k.property)
      (hfact l n).1 (hfact l n).2, hv0 l]

theorem innerOrbit : InnerOrbitStatement.{t,m,e,v,y,w,z,r} :=
  ⟨retainedTranslation, innerOrbitPiece⟩

end Langlands.Endoscopy.Weighted.Unramified
