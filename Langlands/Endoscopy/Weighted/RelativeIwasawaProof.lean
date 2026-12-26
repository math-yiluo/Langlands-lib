import Langlands.Endoscopy.Weighted.RelativeIwasawa
import Langlands.Endoscopy.Weighted.CentralizerHeightSide
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVerticesProof

/-! # Relative heights from rational Iwasawa data: proof

The theorem `relativeIwasawa` proves `RelativeIwasawaStatement`. The first
component of `CentralProjection.iwasawaVertices` evaluates the ordinary height
on an Iwasawa factorization `p * k`: it is `π` of the logarithmic height of the
inner Levi projection of `p`. This gives right invariance under `A.K` and
additivity under left multiplication by the inner parabolic. `localHeight_map`
turns the dual character restriction identity into the projected Levi shift of
the ambient height. On a face, the coarse datum identifies the projection of
the ambient height with the coarse height, which is additive under the chart;
in the Levi factorization of `factor` the parabolic and compact factors lie in
the common norm kernel, so only the inner Levi factor contributes. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Plancherel
open Langlands.Endoscopy.SimultaneousTransfer MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight CentralProjection

attribute [local instance] twistedHeightTopology
universe t e d v y w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G M L MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {D : Type d} [Group D] [TopologicalSpace D] {R' R : Finset E} {b a : Submodule ℝ E}

/-- The ordinary height of an Iwasawa factorization `p * k` in a chamber is `π`
of the logarithmic height of the Levi projection of `p`. -/
private lemma ordinaryHeight_factor [IsAffine MD.X.left] [IsTopologicalGroup D]
    (A : IwasawaFamily D MD ↥(parabolics R a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a)
    (S : ↥(parabolics R a)) (p : A.par S) (k : D) (hk : k ∈ A.K) :
    ordinaryHeight A π (p.val * k) S.val = π (localHeight MD (A.proj S p)).toAdd := by
  classical
  let : MeasurableSpace a := borel a
  let : BorelSpace a := ⟨rfl⟩
  have he := (iwasawaVertices.{t,d,0,e,e,0} A S (volume : Measure a) π ⊥ bot_le).1 S p ⟨k,hk⟩
  simp only [ordinaryHeight, dite_eq_left S.property, Subtype.coe_eta, he, map_neg, neg_neg]

/-- In a fine chamber above `Q`, the projection onto the face space of `Q` of
the ambient height is the coarse height. -/
private lemma project_coarse [IsAffine M.X.left] [IsAffine L.X.left]
    {C : TwistedHeightData B U M R' b} {Q : Finset E}
    {T : TwistedHeightData B U L R' (faceSpace R' b Q)} (W : CoarseIwasawa C Q T)
    {P : Finset E} (hP : P ∈ parabolics R' b) (hp : Q ⊆ P) (g : rationalPoints G) :
    (faceSpace R' b Q).starProjection (C.height g P : E) = (T.height g Q : E) := by
  obtain ⟨m,u,hu,k,hk,rfl⟩ := C.factor P hP g
  obtain ⟨z,hz,l,rfl,h0⟩ := W.radical P hP hp u hu
  obtain ⟨m',hm',he⟩ := W.levi m
  rw [C.height_eq hP hu _ hk, ← he, hm', mul_assoc z, ← map_mul,
    T.height_eq W.chamber hz _ hk, T.leviHeight_mul, h0, zero_add]

/-- Left multiplication by a Levi point times a radical point translates the
height by the Levi height. -/
private lemma height_translate [IsAffine L.X.left]
    {c : Submodule ℝ E} (T : TwistedHeightData B U L R' c) {Q : Finset E}
    (hQ : Q ∈ parabolics R' c) (l : rationalPoints L) {u : rationalPoints G} (hu : u ∈ T.N Q)
    (g : rationalPoints G) :
    T.height (T.embedM l * u * g) Q = T.leviHeight l + T.height g Q := by
  obtain ⟨m,v,hv,k,hk,rfl⟩ := T.factor Q hQ g
  have he : T.embedM l * u * (v * T.embedM m * k) =
      (T.embedM l * (u * v) * (T.embedM l)⁻¹) * T.embedM (l * m) * k := by rw [map_mul]; group
  rw [he, T.height_eq hQ (T.normalizes Q hQ l _ ((T.N Q).mul_mem hu hv)) _ hk,
    T.leviHeight_mul, T.height_eq hQ hv _ hk]

/-- The Levi height vanishes on the common norm kernel. -/
private lemma leviHeight_eq_zero {c : Submodule ℝ E} (T : TwistedHeightData B U L R' c)
    {l : rationalPoints L} (h : l ∈ rationalCommonNormKernel L) : T.leviHeight l = 0 := by
  rw [← rationalNormLogarithm_ker L, MonoidHom.mem_ker] at h
  simp [TwistedHeightData.leviHeight, localHeight, h]

/-- Left multiplication by the inner parabolic adds `π` of the logarithmic
height of its Levi projection. -/
private lemma ordinaryHeight_mul [IsAffine MD.X.left] [IsTopologicalGroup D]
    (A : IwasawaFamily D MD ↥(parabolics R a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a)
    (S : ↥(parabolics R a)) (p : A.par S) (x : D) :
    ordinaryHeight A π (p.val * x) S.val = π (localHeight MD (A.proj S p)).toAdd +
      ordinaryHeight A π x S.val := by
  obtain ⟨q,hq⟩ := A.factor S x
  obtain ⟨k,hk,rfl⟩ : ∃ k ∈ A.K, x = q.val * k := ⟨_, hq, (mul_inv_cancel_left _ _).symm⟩
  rw [ordinaryHeight_factor A π S q k hk, ← mul_assoc, ← Subgroup.coe_mul,
    ordinaryHeight_factor A π S (p * q) k hk]
  simp [map_mul]

/-- The ordinary height is right invariant under the inner compact open. -/
private lemma ordinaryHeight_right [IsAffine MD.X.left] [IsTopologicalGroup D]
    (A : IwasawaFamily D MD ↥(parabolics R a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a)
    (x k : D) (hk : k ∈ A.K) : ordinaryHeight A π (x * k) = ordinaryHeight A π x := by
  classical
  funext S
  by_cases hS : S ∈ parabolics R a
  · let s : ↥(parabolics R a) := ⟨S,hS⟩
    obtain ⟨q,hq⟩ := A.factor s x
    obtain ⟨u,hu,rfl⟩ : ∃ u ∈ A.K, x = q.val * u := ⟨_, hq, (mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc]
    exact (ordinaryHeight_factor A π s q _ (A.K.mul_mem hu hk)).trans
      (ordinaryHeight_factor A π s q u hu).symm
  · simp [ordinaryHeight, hS]

/-- The ambient and ordinary heights of rational Iwasawa data form a relative
pair satisfying every face identity of a chart with the factorizations of
`RelativeIwasawaFace`. -/
theorem relativeIwasawa : RelativeIwasawaStatement.{t,e,d,v,y,w,z} := by
  intro F _ _ _ _ G M MD _ _ _ X B U D _ _ _ _ E _ _ _ R' R b a C A π j rM hj hπ hpos
  have hlev (m : rationalPoints MD) : (C.leviHeight (rationalPoints.map rM m) : E) =
      b.starProjection (π (localHeight MD m).toAdd : E) := by
    have e : (localHeight M (rationalPoints.map rM m)).toAdd =
        (localHeight MD m).toAdd.comp (characterRestrict rM) :=
      AddMonoidHom.ext fun χ => localHeight_map rM m χ
    rw [TwistedHeightData.leviHeight, e, hπ]
  let H : RelativeHeights U j R' R b a := {
    K := C.height
    H := ordinaryHeight A π
    M := A.incl.range
    κ := A.K
    compact := A.compact
    right := fun g _ hk => C.height_right g hk
    innerRight := ordinaryHeight_right A π
    positive := hpos
    shift := by
      rintro ⟨_,m,rfl⟩
      refine ⟨π (localHeight MD m).toAdd, ?_, ?_⟩
      · intro x S hS
        let s : ↥(parabolics R a) := ⟨S,hS⟩
        have e := ordinaryHeight_mul A π s ⟨_, A.mem s m⟩ x
        rw [A.retract] at e
        exact e
      · intro g P hP
        change C.height (j (A.incl m) * g) P = _
        have e := C.height_mul hP (rationalPoints.map rM m) g U.K.one_mem
        rw [mul_one] at e
        rw [hj, e, show C.leviHeight (rationalPoints.map rM m) =
          b.orthogonalProjectionOnto (π (localHeight MD m).toAdd : E) from Subtype.ext (hlev m)] }
  refine ⟨H, rfl, rfl, rfl, rfl, ?_⟩
  intro Y _ BD N _ _ _ Y₀ _ B₀ L _ Q V J T ψ K W
  refine ⟨W.level, ?_⟩
  intro l n
  -- Removing the radical factor leaves the ordinary height unchanged above `V`.
  have hin (S : Finset E) (hS : S ∈ parabolics R a) (hv : V ⊆ S) :
      ordinaryHeight A π (J.i l * n.val) S = ordinaryHeight A π (J.i l) S := by
    let s : ↥(parabolics R a) := ⟨S,hS⟩
    obtain ⟨p,hp,hp'⟩ := W.inside s hv l n
    have e := ordinaryHeight_mul A π s p (J.i l)
    rw [hp, inv_mul_cancel_right, hp'] at e
    simpa [s] using e
  refine ⟨hin, ?_⟩
  intro P hP hq
  let c := faceSpace R' b Q
  have proj := project_coarse W.coarse hP hq
  have rad := W.radical n.val n.property
  -- The projected ambient height of the chart point is the coarse Levi height.
  have hx : c.starProjection (C.height (j (J.i l * n.val)) P : E) = (T.leviHeight (ψ l) : E) := by
    rw [proj, map_mul, W.levi]
    have he := T.height_eq W.coarse.chamber (T.normalizes Q W.coarse.chamber (ψ l) _ rad)
      (ψ l) U.K.one_mem
    rw [mul_one, inv_mul_cancel_right] at he
    rw [he]
  constructor
  · intro g
    change c.starProjection (C.height (j (J.i l * n.val) * g) P : E) =
      c.starProjection (C.height (j (J.i l * n.val)) P : E) + c.starProjection (C.height g P : E)
    rw [hx, proj, proj, map_mul, W.levi, height_translate T W.coarse.chamber _ rad,
      Submodule.coe_add]
  · intro S hS hv
    change c.starProjection (C.height (j (J.i l * n.val)) P : E) =
      c.starProjection (ordinaryHeight A π (J.i l * n.val) S : E)
    rw [hx, hin S hS hv]
    let s : ↥(parabolics R a) := ⟨S,hS⟩
    obtain ⟨p,r,m,k,hk,hl,hp,hr,hr'⟩ := W.factor s hv l
    have ho := ordinaryHeight_factor A π s (p * ⟨_, A.mem s m⟩) (J.i k) (W.small k hk)
    rw [Subgroup.coe_mul, map_mul, hp, one_mul, A.retract] at ho
    obtain ⟨m',he,h0⟩ := W.coarse.levi (rationalPoints.map rM m)
    have hm : ψ l = ψ r * m' * ψ k := by
      apply T.injective
      rw [← W.levi, hl, hr, map_mul, map_mul, W.levi, hj, he, W.levi, map_mul, map_mul]
    have hc := compactSubgroup_le_rationalCommonNormKernel L (K.map ψ.toMonoidHom)
      (W.compact.image ψ.continuous) (show ψ k ∈ K.map ψ.toMonoidHom from ⟨k,hk,rfl⟩)
    have hb (x : E) : c.starProjection (b.starProjection x) = c.starProjection x :=
      congrArg (fun f : E →L[ℝ] E => f x)
        (Submodule.starProjection_comp_starProjection_of_le (faceSpace_le Q))
    change (T.leviHeight (ψ l) : E) = c.starProjection (ordinaryHeight A π (J.i l) s.val : E)
    rw [hl, ho, hm, T.leviHeight_mul, T.leviHeight_mul, leviHeight_eq_zero T hr',
      leviHeight_eq_zero T hc, zero_add, add_zero, h0, hlev, hb]

end Langlands.Endoscopy.Weighted.Unramified
