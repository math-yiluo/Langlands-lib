import Langlands.Endoscopy.Weighted.DiagramCompactness
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Compactness through the matching torus equation (proof) -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v w r

section Compact

variable {H : Type*} [Group H] [TopologicalSpace H]

private theorem compactElement_pow {x : H} (hx : IsCompactElement x) (m : ℕ) :
    IsCompactElement (x ^ m) := by
  unfold IsCompactElement at hx ⊢
  refine IsCompact.of_isClosed_subset hx isClosed_closure (closure_mono ?_)
  intro z hz
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact Subgroup.mem_zpowers_iff.mpr ⟨m * k, by rw [zpow_mul, zpow_natCast]⟩

private theorem compactElement_map {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    (f : H →* K) (hf : Continuous f) {x : H} (hx : IsCompactElement x) :
    IsCompactElement (f x) := by
  unfold IsCompactElement at hx ⊢
  have hc := hx.image hf
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact Set.image_mono subset_closure

private theorem compactElement_comap {K : Type*} [Group K] [TopologicalSpace K]
    (i : H →* K) (hi : IsClosedEmbedding i) {x : H} (hx : IsCompactElement (i x)) :
    IsCompactElement x := by
  unfold IsCompactElement at hx ⊢
  have h := hi.isCompact_preimage hx
  rwa [← MonoidHom.map_zpowers, Subgroup.coe_map, hi.closure_image_eq,
    Set.preimage_image_eq _ hi.injective] at h

private theorem compactElement_of_pow [IsTopologicalGroup H] [T2Space H] {y : H} {m : ℕ}
    (hm : 0 < m) (hy : IsCompactElement (y ^ m)) : IsCompactElement y := by
  let K := (Subgroup.zpowers (y ^ m)).topologicalClosure
  have hK : IsCompact (K : Set H) := hy
  have hyK : y ^ m ∈ K :=
    (Subgroup.zpowers (y ^ m)).le_topologicalClosure (Subgroup.mem_zpowers _)
  let S (r : Fin m) := (fun g => y ^ (r : ℕ) * g) '' (K : Set H)
  have hc : IsCompact (⋃ r, S r) := isCompact_iUnion fun r =>
    hK.image (continuous_const.mul continuous_id)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro z hz
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have ha := Int.emod_nonneg a hm'.ne'
  have hb := Int.emod_lt_of_pos a hm'
  let r : Fin m := ⟨(a % (m : ℤ)).toNat, by omega⟩
  refine Set.mem_iUnion.mpr ⟨r, _, K.zpow_mem hyK (a / (m : ℤ)), ?_⟩
  have hr : ((r : ℕ) : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg ha
  change y ^ (r : ℕ) * (y ^ m) ^ (a / (m : ℤ)) = y ^ a
  rw [← zpow_natCast, hr, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]

private theorem compactElement_of_closedEmbedding_pow {J R K : Type*} [Group J] [Group R]
    [Group K] [TopologicalSpace J] [TopologicalSpace R] [TopologicalSpace K] [T2Space K]
    (i : R →* J) (f : R →* K) (hi : IsClosedEmbedding i) (hf : Continuous f)
    {z : J} {m : ℕ} {x : R} (hz : z ^ m = i x) (hc : IsCompactElement z) :
    IsCompactElement (f x) :=
  compactElement_map f hf (compactElement_comap i hi (hz ▸ compactElement_pow hc m))

end Compact

section Algebra

private theorem pow_apply_of_intertwine {G T : Type*} [Group G] [Monoid T] (θ : MulAut G)
    (t : T →* G) (α : T → T) (h : ∀ s, θ (t s) = t (α s)) (m : ℕ) (s : T) :
    (θ ^ m) (t s) = t (α^[m] s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => rw [pow_succ, MulAut.mul_apply, h, ih, Function.iterate_succ_apply]

private theorem coordinate_pow {G T : Type*} [Group G] [CommGroup T] (θ : MulAut G)
    (t : T →* G) (α : T →* T) (h : ∀ s, θ (t s) = t (α s)) (g : G) (a : T)
    (Y : G ⋊[MonoidHom.id (MulAut G)] MulAut G) (hYl : Y.left = g⁻¹ * t a * θ g)
    (hYr : Y.right = θ) (m : ℕ) :
    (Y ^ m).left = g⁻¹ * t (∏ k ∈ Finset.range m, α^[k] a) * (θ ^ m) g ∧
      (Y ^ m).right = θ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, by rw [pow_succ, SemidirectProduct.mul_right, h2, hYr, pow_succ]⟩
    rw [pow_succ, SemidirectProduct.mul_left, h1, h2, hYl, MonoidHom.id_apply,
      Finset.prod_range_succ, pow_succ θ, MulAut.mul_apply]
    simp only [map_mul, map_inv, pow_apply_of_intertwine θ t α h, mul_assoc,
      mul_inv_cancel_left]

private theorem norm_image {T U : Type*} [CommGroup T] [CommGroup U] (q : T →* U)
    (α : T →* T) (h : ∀ s, q (α s) = q s) (a : T) (m : ℕ) :
    q (∏ k ∈ Finset.range m, α^[k] a) = q a ^ m := by
  have hk : ∀ k s, q (α^[k] s) = q s := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; rw [Function.iterate_succ_apply', h, ih]
  rw [map_prod]
  simp only [hk, Finset.prod_const, Finset.card_range]

private theorem norm_pow_eq_one {T : Type*} [CommGroup T] (α : T →* T) (a s : T) (r n : ℕ)
    (ha : a ^ r = s * (α s)⁻¹) (hn : α^[n] s = s) :
    (∏ k ∈ Finset.range n, α^[k] a) ^ r = 1 := by
  have hterm : ∀ k, (α^[k] a) ^ r = α^[k] s / α^[k + 1] s := by
    intro k
    rw [← iterate_map_pow α, ha, iterate_map_mul, iterate_map_inv, div_eq_mul_inv,
      Function.iterate_succ_apply]
  rw [← Finset.prod_pow, Finset.prod_congr rfl (fun k _ => hterm k), Finset.prod_range_div',
    hn]
  simp

private theorem chart_symm_conj {G X : Type*} [Group G] (B : TwistedSpace G X) (δ₀ : X)
    (g b : G) : (B.chart δ₀).symm (B.conj g (B.left b δ₀)) = g⁻¹ * b * B.ad δ₀ g := by
  have hadj : B.left (B.ad δ₀ g) δ₀ = B.right δ₀ g := (B.chart δ₀).apply_symm_apply _
  rw [Equiv.symm_apply_eq]
  change B.right (B.left g⁻¹ (B.left b δ₀)) g = B.left (g⁻¹ * b * B.ad δ₀ g) δ₀
  rw [B.commute, B.commute, ← hadj, ← B.mul_left, ← B.mul_left]

private theorem realization_step {G X J : Type*} [Group G] [Group J] [TopologicalSpace G]
    [TopologicalSpace J] {B : TwistedSpace G X} {i : G →* J} {k : X → J}
    (hk : TwistedRealization B i k) (δ₀ : X) (g : G) (m : ℕ) :
    k δ₀ ^ m * i g = i ((B.ad δ₀ ^ m) g) * k δ₀ ^ m := by
  have hadj : ∀ g, B.left (B.ad δ₀ g) δ₀ = B.right δ₀ g := fun g =>
    (B.chart δ₀).apply_symm_apply _
  have h1 : ∀ g, k δ₀ * i g = i (B.ad δ₀ g) * k δ₀ := by
    intro g
    rw [← hk.right, ← hadj, hk.left]
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (k δ₀), mul_assoc, h1, ← mul_assoc, ih, pow_succ (B.ad δ₀),
      MulAut.mul_apply, mul_assoc]

private theorem realization_pow {G X J : Type*} [Group G] [Group J] [TopologicalSpace G]
    [TopologicalSpace J] {B : TwistedSpace G X} {i : G →* J} {k : X → J}
    (hk : TwistedRealization B i k) (δ₀ δ : X) (Y : G ⋊[MonoidHom.id (MulAut G)] MulAut G)
    (hYl : Y.left = (B.chart δ₀).symm δ) (hYr : Y.right = B.ad δ₀) (m : ℕ) :
    k δ ^ m = i ((Y ^ m).left) * k δ₀ ^ m ∧ (Y ^ m).right = B.ad δ₀ ^ m := by
  have hkδ : k δ = i ((B.chart δ₀).symm δ) * k δ₀ := by
    have h := hk.left ((B.chart δ₀).symm δ) δ₀
    rwa [show B.left ((B.chart δ₀).symm δ) δ₀ = δ from (B.chart δ₀).apply_symm_apply δ] at h
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, by rw [pow_succ, SemidirectProduct.mul_right, h2, hYr, pow_succ]⟩
    have step := realization_step hk δ₀ ((B.chart δ₀).symm δ) m
    rw [pow_succ (k δ), h1, hkδ, pow_succ Y, SemidirectProduct.mul_left, h2, hYl,
      MonoidHom.id_apply, map_mul, pow_succ (k δ₀)]
    simp only [mul_assoc] at step ⊢
    rw [← mul_assoc (k δ₀ ^ m) (i _), step]
    simp only [mul_assoc]

end Algebra

section Points

private theorem affinePointsTarget_comp {R : CommRingCat.{u}} {G₁ G₂ G₃ : GroupScheme (Spec R)}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (A : CommAlgCat.{u} R) (x : G₁.affinePoints A) :
    G₁.affinePointsTarget (f ≫ g) A x =
      G₂.affinePointsTarget g A (G₁.affinePointsTarget f A x) := by
  simp only [affinePointsTarget_apply]
  exact (Category.assoc _ _ _).symm

private theorem pow_apply_aut {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    (A : CommAlgCat.{u} R) (φ : MulAut (G.affinePoints A)) (β : Aut G)
    (h : ∀ x, φ x = G.affinePointsTarget β.asIso.hom A x) (n : ℕ) (x : G.affinePoints A) :
    (φ ^ n) x = G.affinePointsTarget (β ^ n).asIso.hom A x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, Aut.one_asIso, MulAut.one_apply]
    exact (Category.comp_id x).symm
  | succ n ih =>
    rw [pow_succ, pow_succ, MulAut.mul_apply, Aut.mul_asIso, Iso.trans_hom,
      affinePointsTarget_comp, h, ih]

end Points

/-- Compactness of a positive power of the twisted coordinate, in the ambient points or in
a compatible realization, gives compactness of the endoscopic element; prime-to-`p`
torsion of the two elements is equivalent. -/
theorem diagramCompactness : DiagramCompactnessStatement.{u, v, w, r} := by
  intro F _ _ _ _ _ D Z X A B O gamma δ hpair y
  let _ : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
  let _ : TopologicalSpace (affinePoints D.T.toGrp A) :=
    GroupScheme.affinePointsTopologicalSpace D.T.toGrp A
  let _ : TopologicalSpace (affinePoints D.U.toGrp A) :=
    GroupScheme.affinePointsTopologicalSpace D.U.toGrp A
  let _ : TopologicalSpace (D.G.affinePoints A) := D.G.affinePointsTopologicalSpace A
  let _ : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
  have hA2 : T2Space A := by
    let _ := LocalGalois.Separable.sepClosureNormedField F; exact inferInstance
  have hAr : IsTopologicalRing A := by
    let _ := LocalGalois.Separable.sepClosureNormedField F; exact inferInstance
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : IsClosedImmersion D.t.hom.hom.left := D.maxT.2.1
  have : IsAffine D.T.toGrp.X.left := isAffine_of_isAffineHom D.t.hom.hom.left
  have : IsClosedImmersion D.u.hom.hom.left := D.maxU.2.1
  have : IsAffine D.U.toGrp.X.left := isAffine_of_isAffineHom D.u.hom.hom.left
  have : T2Space (D.G.affinePoints A) := affinePointsT2Space D.G A
  have : T2Space (D.H.affinePoints A) := affinePointsT2Space D.H A
  have : IsTopologicalGroup (D.G.affinePoints A) := affinePointsIsTopologicalGroup D.G A
  have : IsTopologicalGroup (D.H.affinePoints A) := affinePointsIsTopologicalGroup D.H A
  let t : affinePoints D.T.toGrp A →* D.G.affinePoints A := affinePointsTarget D.T.toGrp D.t A
  let j : affinePoints D.U.toGrp A →* D.H.affinePoints A := affinePointsTarget D.U.toGrp D.u A
  let α : affinePoints D.T.toGrp A →* affinePoints D.T.toGrp A :=
    affinePointsTarget D.T.toGrp D.α.asIso.hom A
  let q : affinePoints D.T.toGrp A →* affinePoints D.U.toGrp A := diagramExtensionPoints D.ξ
  let θ := B.ad O.δ
  have ht : IsClosedEmbedding t := isClosedEmbedding_affinePointsTarget D.T.toGrp D.G A D.t
  have hj : IsClosedEmbedding j := isClosedEmbedding_affinePointsTarget D.U.toGrp D.H A D.u
  have hqc : Continuous q := by
    let K := SeparableClosure F
    let _ : TopologicalSpace K := LocalGalois.Separable.sepClosureTopology F
    have : IsTopologicalRing K := hAr
    have : IsAffine (GaloisPointComparison.baseChanged F K D.T.toGrp).X.left := by
      change IsAffine (Limits.pullback D.T.toGrp.X.hom (GaloisPointComparison.baseMap F K))
      infer_instance
    have : IsAffine (GaloisPointComparison.baseChanged F K D.U.toGrp).X.left := by
      change IsAffine (Limits.pullback D.U.toGrp.X.hom (GaloisPointComparison.baseMap F K))
      infer_instance
    let _ : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F K D.T.toGrp)) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology K
        (GaloisPointComparison.baseChanged F K D.T.toGrp).X
    let _ : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F K D.U.toGrp)) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology K
        (GaloisPointComparison.baseChanged F K D.U.toGrp).X
    have hξ : Continuous (fun p : rationalPoints (GaloisPointComparison.baseChanged F K
        D.T.toGrp) => p ≫ D.ξ.hom.hom) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap K D.ξ.hom.hom
    exact (GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F K D.U.toGrp).continuous.comp
      (hξ.comp (GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F K
        D.T.toGrp).symm.continuous)
  have hθ : ∀ x, θ x = D.G.affinePointsTarget D.θ.asIso.hom A x := fun x =>
    DFunLike.congr_fun O.action x
  have hθt : ∀ s, θ (t s) = t (α s) := by
    intro s
    rw [hθ]
    have h1 := affinePointsTarget_comp D.t D.θ.asIso.hom A s
    have h2 := affinePointsTarget_comp D.α.asIso.hom D.t A s
    rw [D.restrict] at h1
    exact h1.symm.trans h2
  have hqα : ∀ s, q (α s) = q s := by
    intro s
    have h1 : q (s * (α s)⁻¹) = 1 := (D.quotient.2 _).2 ⟨s, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1.symm
  obtain ⟨a, g, h, hδ, hγ⟩ : ∃ (a : affinePoints D.T.toGrp A) (g : D.G.affinePoints A)
      (h : D.H.affinePoints A), δ = B.conj g (B.left (t a) O.δ) ∧
        gamma = MulAut.conj h (j (q a)) := hpair
  have hyl0 : y.left = (B.chart O.δ).symm δ := by simp [y, diagramTwistedCoordinate]
  have hyr : y.right = θ := by simp [y, θ, diagramTwistedCoordinate]
  have hyl : y.left = g⁻¹ * t a * θ g := by rw [hyl0, hδ, chart_symm_conj]
  have hpow := fun m => coordinate_pow θ t α hθt g a y hyl hyr m
  have hγpow : ∀ m, gamma ^ m = MulAut.conj h (j (q (∏ k ∈ Finset.range m, α^[k] a))) := by
    intro m
    rw [hγ, norm_image q α hqα a m, map_pow, map_pow]
  have part1 : ∀ m : ℕ, 0 < m → ∀ x : D.G.affinePoints A, y ^ m = SemidirectProduct.inl x →
      IsCompactElement x → IsCompactElement gamma := by
    intro m hm x hx hc
    obtain ⟨hl, hr⟩ := hpow m
    have hθm : θ ^ m = 1 := by rw [← hr, hx]; rfl
    rw [hx, SemidirectProduct.left_inl, hθm, MulAut.one_apply] at hl
    have htN : t (∏ k ∈ Finset.range m, α^[k] a) = g * x * g⁻¹ := by rw [hl]; group
    have hcN : IsCompactElement (t (∏ k ∈ Finset.range m, α^[k] a)) := by
      rw [htN]
      exact compactElement_map (MulAut.conj g).toMonoidHom
        ((continuous_const.mul continuous_id).mul continuous_const) hc
    have hN := compactElement_comap t ht hcN
    apply compactElement_of_pow hm
    rw [hγpow m]
    exact compactElement_map ((MulAut.conj h).toMonoidHom.comp (j.comp q))
      ((continuous_const.mul ((continuous_affinePointsTarget D.U.toGrp A D.u).comp hqc)).mul
        continuous_const) hN
  have part2 : DiagramTorsion (residueChar F) y ↔ DiagramTorsion (residueChar F) gamma := by
    constructor
    · rintro ⟨n, hn, hcop, hyn⟩
      refine ⟨n, hn, hcop, ?_⟩
      obtain ⟨hl, hr⟩ := hpow n
      have hθn : θ ^ n = 1 := by rw [← hr, hyn]; rfl
      rw [hyn, SemidirectProduct.one_left, hθn, MulAut.one_apply] at hl
      have htN : t (∏ k ∈ Finset.range n, α^[k] a) = 1 := by
        calc t (∏ k ∈ Finset.range n, α^[k] a)
            = g * (g⁻¹ * t (∏ k ∈ Finset.range n, α^[k] a) * g) * g⁻¹ := by group
          _ = 1 := by rw [← hl]; group
      have hN : ∏ k ∈ Finset.range n, α^[k] a = 1 := ht.injective (htN.trans (map_one t).symm)
      rw [hγpow, hN, map_one, map_one, map_one]
    · rintro ⟨r', hr', hcop, hγr⟩
      obtain ⟨n, hn, hncop, hθn⟩ := O.tame
      refine ⟨n * r', Nat.mul_pos hn hr', Nat.Coprime.mul_right hncop hcop, ?_⟩
      have hqa : q (a ^ r') = 1 := by
        apply hj.injective
        rw [map_one]
        apply (MulAut.conj h).injective
        rw [map_one, map_pow, map_pow, map_pow, ← hγ, hγr]
      obtain ⟨s, hs⟩ := (D.quotient.2 (a ^ r')).1 hqa
      have hθ1 : θ ^ n = 1 := MulEquiv.ext fun x => by
        rw [pow_apply_aut (G := D.G) A θ D.θ hθ n x, hθn, Aut.one_asIso, MulAut.one_apply]
        exact Category.comp_id x
      have hαn : α^[n] s = s := ht.injective (by
        rw [← pow_apply_of_intertwine θ t α hθt, hθ1, MulAut.one_apply])
      have hN : (∏ k ∈ Finset.range n, α^[k] a) ^ r' = 1 := norm_pow_eq_one α a s r' n hs hαn
      obtain ⟨hl, hr⟩ := hpow n
      have hyn : y ^ n =
          SemidirectProduct.inl (g⁻¹ * t (∏ k ∈ Finset.range n, α^[k] a) * g) := by
        refine SemidirectProduct.ext ?_ ?_
        · rw [hl, hθ1, MulAut.one_apply, SemidirectProduct.left_inl]
        · rw [hr, hθ1, SemidirectProduct.right_inl]
      have hX : (g⁻¹ * t (∏ k ∈ Finset.range n, α^[k] a) * g) ^ r' = 1 := by
        have hc : g⁻¹ * t (∏ k ∈ Finset.range n, α^[k] a) * g =
            MulAut.conj g⁻¹ (t (∏ k ∈ Finset.range n, α^[k] a)) := by
          simp
        rw [hc, ← map_pow, ← map_pow, hN, map_one, map_one]
      rw [pow_mul, hyn, ← map_pow, hX, map_one]
  refine ⟨part1, part2, ?_⟩
  intro J _ _
  refine ⟨?_, ?_⟩
  · intro R _ _ i f hi hf z m hm x hz hy hc
    exact part1 m hm (f x) hy (compactElement_of_closedEmbedding_pow i f hi hf hz hc)
  · intro i k hk hfin hc
    have hn : 0 < orderOf (k O.δ) := hfin.orderOf_pos
    have hkn : k O.δ ^ orderOf (k O.δ) = 1 := pow_orderOf_eq_one _
    obtain ⟨hl, hr⟩ := realization_pow hk O.δ δ y hyl0 hyr (orderOf (k O.δ))
    have hθ1 : θ ^ orderOf (k O.δ) = 1 := MulEquiv.ext fun x => hk.embedding.injective (by
      have h := realization_step hk O.δ x (orderOf (k O.δ))
      rw [hkn, one_mul, mul_one] at h
      rw [MulAut.one_apply]
      exact h.symm)
    have hyn : y ^ orderOf (k O.δ) = SemidirectProduct.inl ((y ^ orderOf (k O.δ)).left) :=
      SemidirectProduct.ext rfl (by rw [hr, hθ1, SemidirectProduct.right_inl])
    have hz : k δ ^ orderOf (k O.δ) = i ((y ^ orderOf (k O.δ)).left) := by
      rw [hl, hkn, mul_one]
    exact part1 _ hn _ hyn
      (compactElement_of_closedEmbedding_pow i (MonoidHom.id _) hk.embedding continuous_id hz hc)

end Langlands.Endoscopy.Weighted
