import Langlands.Endoscopy.Rigid.DerivedCentreFirstMap
import Langlands.Endoscopy.Rigid.QuotientMapProof
import Langlands.Endoscopy.Rigid.InnerTwistExistence
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.GroupScheme.SimplyConnected.CoverExistenceProof
import Langlands.GroupScheme.Reductive.RelativeCentralQuotientProof
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Commutative.MultiplicativePartExistence
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected

/-! # Injectivity of `H¹(u → W, Z → G) → H¹(Γ, G/Z)` over a `p`-adic field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid

open GroupScheme TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

section Algebra

variable {M B : Type*} [Monoid M] [Group B] [MulDistribMulAction M B]

/-- Twisting a coboundary relation by a central element `c₀` multiplies it by `c₀⁻¹ m(c₀)`. -/
theorem conj_mul_central (m : M) (x X c₀ : B) (hc₀ : c₀ ∈ Subgroup.center B) :
    (x * c₀)⁻¹ * X * m • (x * c₀) = x⁻¹ * X * m • x * (c₀⁻¹ * m • c₀) := by
  have h := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc₀) (x⁻¹ * X * m • x)
  calc (x * c₀)⁻¹ * X * m • (x * c₀) = c₀⁻¹ * (x⁻¹ * X * m • x) * m • c₀ := by
        rw [smul_mul', mul_inv_rev]; group
    _ = (x⁻¹ * X * m • x) * c₀⁻¹ * m • c₀ := by rw [← h]
    _ = _ := by group

/-- A central factor can be moved out of a twisted conjugate. -/
theorem conj_central_right (m : M) (x X c : B) (hc : c ∈ Subgroup.center B) :
    x⁻¹ * (X * c) * m • x = x⁻¹ * X * m • x * c := by
  have h := Subgroup.mem_center_iff.mp hc (m • x)
  calc x⁻¹ * (X * c) * m • x = x⁻¹ * X * (c * m • x) := by group
    _ = x⁻¹ * X * (m • x * c) := by rw [h]
    _ = _ := by group

end Algebra

section Twist

variable {M C B : Type*} [Monoid M] [Group C] [Group B] [MulDistribMulAction M C]
  [MulDistribMulAction M B]

/-- The group-theoretic core of the twisting argument. Let `P : C → B` be equivariant, let
`z = k⁻¹ P(y) m(k) c` with `c` central, and let `β = s⁻¹ m(s) = h⁻¹ y m(h) y⁻¹` with `P(β)`
central. For `t = P(s) c₀` and `g = k⁻¹ P(h) k c₀` (with `c₀` central),
`z · t⁻¹ m(t) = g⁻¹ z m(g)`. -/
theorem twist_conj_eq (m : M) (P : C →* B) (hP : ∀ x, P (m • x) = m • P x)
    (k c c₀ : B) (yv h s : C) (hc : c ∈ Subgroup.center B) (hc₀ : c₀ ∈ Subgroup.center B)
    (hβ : s⁻¹ * m • s = h⁻¹ * yv * m • h * yv⁻¹)
    (hPβ : P (s⁻¹ * m • s) ∈ Subgroup.center B) :
    k⁻¹ * P yv * m • k * c * ((P s * c₀)⁻¹ * m • (P s * c₀)) =
      (k⁻¹ * P h * k * c₀)⁻¹ * (k⁻¹ * P yv * m • k * c) * m • (k⁻¹ * P h * k * c₀) := by
  have hβy : h⁻¹ * yv * m • h = (s⁻¹ * m • s) * yv := by rw [hβ]; group
  have h1 : (P s * c₀)⁻¹ * m • (P s * c₀) = P (s⁻¹ * m • s) * (c₀⁻¹ * m • c₀) := by
    have h := conj_mul_central m (P s) 1 c₀ hc₀
    simp only [mul_one] at h
    rw [h, map_mul, map_inv, hP]
  have h2 : (k⁻¹ * P h * k)⁻¹ * (k⁻¹ * P yv * m • k * c) * m • (k⁻¹ * P h * k) =
      P (s⁻¹ * m • s) * (k⁻¹ * P yv * m • k * c) := by
    rw [conj_central_right m _ _ c hc]
    have h3 : (k⁻¹ * P h * k)⁻¹ * (k⁻¹ * P yv * m • k) * m • (k⁻¹ * P h * k) =
        k⁻¹ * P (h⁻¹ * yv * m • h) * m • k := by
      rw [map_mul, map_mul, map_inv, hP]
      simp only [smul_mul', smul_inv']
      group
    rw [h3, hβy, map_mul]
    have h4 := Subgroup.mem_center_iff.mp hPβ k⁻¹
    calc k⁻¹ * (P (s⁻¹ * m • s) * P yv) * m • k * c =
        (k⁻¹ * P (s⁻¹ * m • s)) * P yv * m • k * c := by group
      _ = P (s⁻¹ * m • s) * (k⁻¹ * P yv * m • k * c) := by rw [h4]; group
  rw [conj_mul_central m (k⁻¹ * P h * k) (k⁻¹ * P yv * m • k * c) c₀ hc₀, h2, h1]
  have h5 := Subgroup.mem_center_iff.mp hPβ (k⁻¹ * P yv * m • k * c)
  rw [← h5]
  group

end Twist


section Schemes

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "𝔸" => CommAlgCat.of F K

/-- The centre of a simply connected cover `π : C → D` is the preimage of the centre of `D`
(the central quotient `D = C/ker π` of the reductive group `C`). -/
theorem comap_center_eq_of_isSimplyConnectedCover {C D : GroupScheme (Spec (CommRingCat.of F))}
    {π : C ⟶ D} (hπ : IsSimplyConnectedCover π) : (center D).comap π = center C := by
  have := hπ.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨-, h, -⟩ := relativeCentralQuotient _ C
    hπ.isSimplyConnected.isSemisimple.isConnectedReductive.isReductive _ (kernelι π)
    (CommutativeDecomposition.isClosedSubgroup_kernelι π) hπ.isCentralIsogeny.isCentral_kernelι
    hπ.isCentralIsogeny.kernel_flat D π
    ⟨hπ.isCentralIsogeny.flat, hπ.isCentralIsogeny.surjective,
      hπ.isCentralIsogeny.locallyOfFinitePresentation, rfl⟩
  exact h

/-- A `K`-point in the scheme-theoretic centre lies in the centre of the group of `K`-points. -/
theorem mem_center_affinePoints {H : GroupScheme (Spec (CommRingCat.of F))}
    {x : H.affinePoints 𝔸} (hx : x ∈ (center H).carrier _) :
    x ∈ Subgroup.center (H.affinePoints 𝔸) :=
  Subgroup.mem_center_iff.mpr fun y =>
    ((by simpa only [Category.id_comp] using (hx _ (𝟙 _) y).eq : x * y = y * x)).symm

/-- Simple connectedness transfers along an isomorphism over `K`: both groups are simply
connected exactly when their base changes to `K` are. -/
theorem isSimplyConnected_of_localGroupIso {C C' : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso C C' (pointTest F K)) (hC : IsSimplyConnected C) :
    IsSimplyConnected C' :=
  (isSimplyConnected_fieldExtension_iff (K := K) C').mp
    (IsSimplyConnected.of_iso e.toBaseChangeIso.symm
      ((isSimplyConnected_fieldExtension_iff (K := K) C).mpr hC))

/-- Kneser's theorem in twisted form. Let `C` be simply connected over a `p`-adic field, `y` a
rigid cocycle of `[Z_C → C]` and `b` a locally constant Galois cocycle of `C(K)` with central
values. Twisting `C` by `y` gives a simply connected inner form `C'` with `ψ : C(K) ≅ C'(K)`, and
`ψ ∘ b` is a cocycle of `C'`; it is a coboundary, i.e. `b(σ) = h⁻¹ y(w) σ(h) y(w)⁻¹` for
`w ↦ σ`. -/
theorem exists_twisted_coboundary [IsGalois F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (W : UExtension F K)
    {C Zc : GroupScheme (Spec (CommRingCat.of F))} {zc : Zc ⟶ C} [Mono zc.hom.hom]
    [IsAffineHom C.X.hom] [IsAffineHom Zc.X.hom] (hC : IsSimplyConnected C) (hzc : IsCentral zc)
    (y : RigidCocycle W (C.affinePoints 𝔸) (pointSubgroup K zc))
    (b : Cocycle (K ≃ₐ[F] K) (C.affinePoints 𝔸)) (hb : IsLocallyConstant b.val)
    (hbc : ∀ σ, b.val σ ∈ Subgroup.center (C.affinePoints 𝔸)) :
    ∃ h : C.affinePoints 𝔸, ∀ w : W.carrier,
      b.val (W.proj w) = h⁻¹ * y.val.val w * W.proj w • h * (y.val.val w)⁻¹ := by
  obtain ⟨t, htA, hty⟩ := exists_rigidInnerTwist_of_cocycle W inferInstance inferInstance hzc y
  have : IsAffineHom t.target.X.hom := htA
  have hC' : IsSimplyConnected t.target := isSimplyConnected_of_localGroupIso t.iso hC
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = isoPoints t.iso := ⟨_, rfl⟩
  have htw : ∀ (w : W.carrier) (g : C.affinePoints 𝔸),
      ψ (y.val.val w * (W.proj w • g) * (y.val.val w)⁻¹) = W.proj w • ψ g := by
    intro w g
    have h1 := t.twist w (W.proj w • g)
    rw [inv_smul_smul, hty, ← hψ] at h1
    rw [← h1, MulEquiv.apply_symm_apply]
  have hcen : ∀ σ τ : K ≃ₐ[F] K, σ • b.val τ ∈ Subgroup.center (C.affinePoints 𝔸) := by
    intro σ τ
    have h1 : σ • b.val τ = (b.val σ)⁻¹ * b.val (σ * τ) := by rw [b.property]; group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hbc σ)) (hbc _)
  let c' : Cocycle (K ≃ₐ[F] K) (t.target.affinePoints 𝔸) :=
    ⟨fun σ => ψ (b.val σ), fun σ τ => by
      obtain ⟨w, rfl⟩ := W.surjective_proj σ
      dsimp only
      rw [b.property, map_mul, ← htw w (b.val τ),
        Subgroup.mem_center_iff.mp (hcen (W.proj w) τ) (y.val.val w), mul_inv_cancel_right]⟩
  have hlc : IsLocallyConstant c'.val := hb.comp ψ
  obtain ⟨a, ha⟩ := Quotient.exact (LocalDuality.simplyConnectedH1 F K t.target hC' c' hlc)
  refine ⟨(ψ.symm a)⁻¹, fun w => ?_⟩
  apply ψ.injective
  have h1 : (1 : t.target.affinePoints 𝔸) = a⁻¹ * ψ (b.val (W.proj w)) * W.proj w • a :=
    ha (W.proj w)
  have h2 := htw w (ψ.symm a)
  rw [MulEquiv.apply_symm_apply] at h2
  rw [smul_inv', inv_inv, show ψ.symm a * y.val.val w * (W.proj w • ψ.symm a)⁻¹ *
      (y.val.val w)⁻¹ = ψ.symm a * (y.val.val w * W.proj w • ψ.symm a * (y.val.val w)⁻¹)⁻¹ by
      group, map_mul, map_inv, h2, MulEquiv.apply_symm_apply]
  calc ψ (b.val (W.proj w)) =
      a * (a⁻¹ * ψ (b.val (W.proj w)) * W.proj w • a) * (W.proj w • a)⁻¹ := by group
    _ = a * (W.proj w • a)⁻¹ := by rw [← h1, mul_one]

end Schemes

section Key

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G D Zd Gbar Gad : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {zd : Zd ⟶ D}

local notation "𝔸" => CommAlgCat.of F K

set_option maxHeartbeats 1000000 in
/-- The key step of the injectivity of `H¹(u → W, Z → G) → H¹(Γ, Ḡ)` over a `p`-adic field
(`Z` the centre of the derived subgroup, `ad : G → G_ad` the adjoint quotient). If `t ∈ G(K)`
has central coboundary `σ ↦ t⁻¹ σ(t)`, then multiplying a rigid cocycle `z` by it does not change
its class. Proof: with `π : C → G_der` the simply connected cover and `P = π ≫ d`, Kaletha's
Proposition 3.6 for `[Z_C → C]` and `C → G_ad` gives a rigid cocycle `y` of `C` with
`z = k⁻¹ P(y) w(k) c`, `c` central. Write `t = P(s) c₀` with `c₀` central; `b(σ) = s⁻¹ σ(s)` is
central, so by Kneser's theorem for the twist of `C` by `y`, `b(σ) = h⁻¹ y(w) σ(h) y(w)⁻¹`, and
`g = k⁻¹ P(h) k c₀` satisfies `z · t⁻¹ w(t) = g⁻¹ z w(g)`. -/
theorem derivedCentre_central_twist [IsSepClosure F K] [IsAlgClosed K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd)
    {ad : G ⟶ Gad} (hp : IsAdjointQuotient ad)
    (z : RigidCocycle W (G.affinePoints 𝔸) (pointSubgroup K (zd ≫ d)))
    (t : G.affinePoints 𝔸) (ht : ∀ σ : K ≃ₐ[F] K, t⁻¹ * σ • t ∈ (center G).carrier _) :
    ∃ g : G.affinePoints 𝔸,
      ∀ w, z.val.val w * (t⁻¹ * w • t) = g⁻¹ * z.val.val w * w • g := by
  classical
  have : IsGalois F K := IsSepClosure.isGalois
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hcent := hG.isCentral_derivedCentre hd hz
  -- the simply connected cover `π : C → D` and the finite centre `Z_C` of `C`
  have hDss : IsSemisimple D := derivedSubgroupSemisimple F G D d hG hd
  obtain ⟨C, π, hπ⟩ := simplyConnectedCoverExistence F D hDss
  have hC := hπ.isSimplyConnected
  have hCr := hC.isSemisimple.isConnectedReductive
  have : IsAffineHom C.X.hom := hCr.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : Smooth C.X.hom := hCr.smooth
  obtain ⟨Zc, zc, hzc, hZcfin⟩ := hC.isSemisimple.hasFiniteCenter
  have : IsClosedImmersion zc.hom.hom.left := hzc.1
  have : Mono zc.hom.hom := Over.mono_of_mono_left _
  have : IsFinite Zc.X.hom := hZcfin
  have hzcc : IsCentral zc := (isCentral_iff_range_le_center zc).mpr hzc.2.le
  have : IsAffineHom D.X.hom := hDss.isConnectedReductive.isAffineHom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : Surjective π.hom.hom.left := hπ.isCentralIsogeny.surjective
  have : LocallyOfFinitePresentation π.hom.hom.left :=
    hπ.isCentralIsogeny.locallyOfFinitePresentation
  have : IsFinite π.hom.hom.left := hπ.isCentralIsogeny.isFinite
  have hπs : Function.Surjective (C.affinePointsTarget π 𝔸) :=
    affinePointsTarget_surjective_of_isAlgClosed K π
  -- `p = π ≫ d ≫ ad : C → G_ad` is surjective on `K`-points with kernel `Z_C(K)`
  have hpsurj : Function.Surjective (C.affinePointsTarget ((π ≫ d) ≫ ad) 𝔸) := by
    intro y
    obtain ⟨g, rfl⟩ := hp.affinePointsTarget_surjective K y
    obtain ⟨c, e, hc, rfl⟩ := hG.exists_central_mul_derived hd K g
    obtain ⟨x, rfl⟩ := hπs e
    refine ⟨x, ?_⟩
    have hc' : G.affinePointsTarget ad 𝔸 c = 1 := (hp.mem_center_iff c).mp hc
    rw [map_mul, hc', one_mul]
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have hpker : ∀ x : C.affinePoints 𝔸,
      C.affinePointsTarget ((π ≫ d) ≫ ad) 𝔸 x = 1 ↔ x ∈ pointSubgroup K zc := by
    intro x
    have e1 : C.affinePointsTarget ((π ≫ d) ≫ ad) 𝔸 x =
        (x ≫ π.hom.hom ≫ d.hom.hom) ≫ ad.hom.hom := by
      simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
    rw [e1, ← hp.mem_center_iff, ← Category.assoc, ← SubgroupFunctor.mem_comap,
      ← hG.center_eq_comap_of_isDerivedSubgroup hd, ← SubgroupFunctor.mem_comap,
      comap_center_eq_of_isSimplyConnectedCover hπ, ← hzc.2, SubgroupFunctor.mem_range]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩
  -- abstract the maps on `K`-points
  obtain ⟨P, hPdef⟩ : ∃ P : C.affinePoints 𝔸 →* G.affinePoints 𝔸,
      P = C.affinePointsTarget (π ≫ d) 𝔸 := ⟨_, rfl⟩
  have hPσ : ∀ (σ : K ≃ₐ[F] K) x, P (σ • x) = σ • P x := by
    subst hPdef; exact affinePointsTarget_smul (π ≫ d)
  have hpP : ∀ x, C.affinePointsTarget ((π ≫ d) ≫ ad) 𝔸 x = G.affinePointsTarget ad 𝔸 (P x) := by
    subst hPdef; intro x; exact (affinePointsTarget_comp_apply' x).symm
  have hPπ : ∀ x, P x = D.affinePointsTarget d 𝔸 (C.affinePointsTarget π 𝔸 x) := by
    subst hPdef; intro x; simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have hAdc : ∀ x : G.affinePoints 𝔸, G.affinePointsTarget ad 𝔸 x = 1 →
      x ∈ Subgroup.center (G.affinePoints 𝔸) := fun x hx =>
    mem_center_affinePoints ((hp.mem_center_iff x).mpr hx)
  -- the locally constant class of `ad ∘ z` and Proposition 3.6
  obtain ⟨s, ξ, hs, hps, -, -⟩ := id hW
  have hadZ : ∀ g ∈ pointSubgroup K (zd ≫ d), G.affinePointsTarget ad 𝔸 g = 1 := by
    rintro _ ⟨y, rfl⟩
    exact (hp.mem_center_iff _).mp (hcent _ y)
  have hcong : ∀ {v w : W.carrier}, W.proj v = W.proj w →
      G.affinePointsTarget ad 𝔸 (z.val.val v) = G.affinePointsTarget ad 𝔸 (z.val.val w) :=
    fun h => quotient_cocycle_congr W _ hadZ z h
  let c₀ : Cocycle (K ≃ₐ[F] K) (Gad.affinePoints 𝔸) :=
    ⟨fun σ => G.affinePointsTarget ad 𝔸 (z.val.val (s σ)), fun σ τ => by
      dsimp only
      rw [hcong (v := s (σ * τ)) (w := s σ * s τ) (by rw [map_mul, hps, hps, hps]),
        z.val.property, map_mul, W.smul_def, affinePointsTarget_smul, hps]⟩
  have hc₀ : IsLocallyConstant c₀.val :=
    (z.property.1.comp_continuous hs).comp (G.affinePointsTarget ad 𝔸)
  obtain ⟨x, hx⟩ := (quotientMapStatement F K inv hinv W hW C Zc Gad zc hzcc hZcfin
    ((π ≫ d) ≫ ad) hpsurj hpker).1 ⟨Quotient.mk _ c₀, c₀, hc₀, rfl⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  obtain ⟨kb, hkb⟩ := Quotient.exact hx
  have hpZ : ∀ g ∈ pointSubgroup K zc, C.affinePointsTarget ((π ≫ d) ≫ ad) 𝔸 g = 1 :=
    fun g hg => (hpker g).mpr hg
  have hzw : ∀ w, G.affinePointsTarget ad 𝔸 (z.val.val w) =
      kb⁻¹ * G.affinePointsTarget ad 𝔸 (P (y.val.val w)) * W.proj w • kb := by
    intro w
    rw [← hpP, ← hcong (hps (W.proj w)), ← quotient_cocycle_congr W _ hpZ y
      (Function.surjInv_eq W.surjective_proj (W.proj w))]
    exact hkb (W.proj w)
  obtain ⟨k, rfl⟩ := hp.affinePointsTarget_surjective K kb
  -- `z(w) = k⁻¹ P(y(w)) w(k) c(w)` with `c(w)` central
  have hcw : ∀ w, (k⁻¹ * P (y.val.val w) * W.proj w • k)⁻¹ * z.val.val w ∈
      Subgroup.center (G.affinePoints 𝔸) := by
    intro w
    apply hAdc
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, hzw w, affinePointsTarget_smul]
    group
  -- `t = P(s₀) c₁` with `c₁` central
  obtain ⟨c₁, e₀, hc₁, hte⟩ := hG.exists_central_mul_derived hd K t
  obtain ⟨s₀, rfl⟩ := hπs e₀
  have hc₁' := mem_center_affinePoints hc₁
  have hts : t = P s₀ * c₁ := by
    rw [hte, ← hPπ]
    exact (Subgroup.mem_center_iff.mp hc₁' _).symm
  -- `b(σ) = s₀⁻¹ σ(s₀)` is central in `C(K)`
  have hbZ : ∀ σ : K ≃ₐ[F] K, s₀⁻¹ * σ • s₀ ∈ pointSubgroup K zc := by
    intro σ
    rw [← hpker, hpP, map_mul, map_inv, hPσ]
    have hAt : G.affinePointsTarget ad 𝔸 (t⁻¹ * σ • t) = 1 := (hp.mem_center_iff _).mp (ht σ)
    have hAc : G.affinePointsTarget ad 𝔸 c₁ = 1 := (hp.mem_center_iff _).mp hc₁
    have hPs : P s₀ = t * c₁⁻¹ := by rw [hts, mul_inv_cancel_right]
    rw [hPs]
    simp only [map_mul, map_inv, affinePointsTarget_smul, smul_mul', smul_inv', hAc, inv_one,
      smul_one, mul_one] at hAt ⊢
    exact hAt
  let b : Cocycle (K ≃ₐ[F] K) (C.affinePoints 𝔸) :=
    ⟨fun σ => s₀⁻¹ * σ • s₀, fun σ τ => by
      dsimp only
      rw [mul_smul, smul_mul', smul_inv']
      group⟩
  have hb : IsLocallyConstant b.val :=
    (IsLocallyConstant.const s₀⁻¹).mul (isLocallyConstant_smul_affinePoint F K C s₀)
  have hbc : ∀ σ, b.val σ ∈ Subgroup.center (C.affinePoints 𝔸) := fun σ =>
    pointSubgroup_le_center hzcc (hbZ σ)
  obtain ⟨h, hh⟩ := exists_twisted_coboundary W hC hzcc y b hb hbc
  refine ⟨k⁻¹ * P h * k * c₁, fun w => ?_⟩
  obtain ⟨cw, hcwc, hzdec⟩ : ∃ cw ∈ Subgroup.center (G.affinePoints 𝔸),
      z.val.val w = k⁻¹ * P (y.val.val w) * W.proj w • k * cw :=
    ⟨_, hcw w, by group⟩
  have hPβ : P (s₀⁻¹ * W.proj w • s₀) ∈ Subgroup.center (G.affinePoints 𝔸) := by
    apply hAdc
    rw [← hpP]
    exact (hpker _).mpr (hbZ _)
  rw [hzdec, W.smul_def, W.smul_def, hts]
  exact twist_conj_eq (W.proj w) P (hPσ (W.proj w)) k cw c₁ (y.val.val w) h s₀ hcwc hc₁'
    (hh w) hPβ

end Key

section Injective

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G D Zd Gbar Gad : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {zd : Zd ⟶ D}
  {q : G ⟶ Gbar} {a : Gbar ⟶ Gad}

local notation "𝔸" => CommAlgCat.of F K

/-- Over a `p`-adic field, when `G` has a split maximal torus, the map
`H¹(u → W, Z → G) → H¹(Γ, Ḡ)` (with `Z` the centre of the derived subgroup) is injective. If two
classes have the same image, after conjugation they differ by a rigid cocycle `e` with values in
`Z(K)`; `e` is a coboundary `t⁻¹ w(t)` (`derivedCentre_rigid_trivial_of_conj`) with central
values, and multiplying by it does not change the class (`derivedCentre_central_twist`). -/
theorem derivedCentre_first_injective [IsSepClosure F K] [IsAlgClosed K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd)
    (hp : IsAdjointQuotient (q ≫ a)) (hq : Function.Surjective (G.affinePointsTarget q 𝔸))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d))
    (hsplit : HasSplitMaximalTorus G) :
    Function.Injective (schemeToQuotient W (zd ≫ d) q (fun x => (hker _).mpr ⟨x, rfl⟩)) := by
  classical
  have : CharZero F := hinv.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hU : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i) :=
    levelProj_surjective_of_isSepClosed
  have := hG.isAffineHom
  have := hG.smooth
  have hcent := hG.isCentral_derivedCentre hd hz
  intro x₁ x₂ hx
  induction x₁ using Quotient.inductionOn with
  | h z₁ => ?_
  induction x₂ using Quotient.inductionOn with
  | h z₂ => ?_
  obtain ⟨b, hb⟩ := Quotient.exact hx
  obtain ⟨g, rfl⟩ := hq b
  have hZq : ∀ y ∈ pointSubgroup K (zd ≫ d), G.affinePointsTarget q 𝔸 y = 1 :=
    fun y hy => (hker y).mpr hy
  have hmem : ∀ w, (z₂.val.val w)⁻¹ * (g⁻¹ * z₁.val.val w * w • g) ∈
      pointSubgroup K (zd ≫ d) := by
    intro w
    have hsi := Function.surjInv_eq W.surjective_proj (W.proj w)
    have h1 : G.affinePointsTarget q 𝔸 (z₂.val.val w) = (G.affinePointsTarget q 𝔸 g)⁻¹ *
        G.affinePointsTarget q 𝔸 (z₁.val.val w) * W.proj w • G.affinePointsTarget q 𝔸 g := by
      rw [← quotient_cocycle_congr W _ hZq z₂ hsi, ← quotient_cocycle_congr W _ hZq z₁ hsi]
      exact hb (W.proj w)
    apply (hker _).mp
    rw [map_mul, map_inv, h1, map_mul, map_mul, map_inv, W.smul_def, affinePointsTarget_smul]
    group
  obtain ⟨e, he⟩ := exists_rigidCocycle_quotient W hU (pointSubgroup_le_center hcent) z₂ z₁ g
    (isLocallyConstant_smul_affinePoint F K G g) hmem
  have htriv := derivedCentre_rigid_trivial_of_conj hinv W hW hG hd hz hsplit e 1 fun w => by
    rw [inv_one, one_mul, smul_one, mul_one, he]
    exact hmem w
  obtain ⟨t, ht⟩ := Quotient.exact htriv
  have het : ∀ w, e.val.val w = t * (w • t)⁻¹ := by
    intro w
    have h1 : (1 : G.affinePoints 𝔸) = t⁻¹ * e.val.val w * w • t := ht w
    calc e.val.val w = t * (t⁻¹ * e.val.val w * w • t) * (w • t)⁻¹ := by group
      _ = t * (w • t)⁻¹ := by rw [← h1, mul_one]
  have ht' : ∀ σ : K ≃ₐ[F] K, t⁻¹⁻¹ * σ • t⁻¹ ∈ (center G).carrier _ := by
    intro σ
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    rw [inv_inv, smul_inv', ← W.smul_def, ← het w, he w]
    obtain ⟨y, hy⟩ := hmem w
    rw [← hy]
    exact hcent _ y
  obtain ⟨g', hg'⟩ := derivedCentre_central_twist hinv W hW hG hd hz hp z₂ t⁻¹ ht'
  apply Quotient.sound
  refine ⟨g * g'⁻¹, fun w => ?_⟩
  have h1 := hg' w
  rw [inv_inv, smul_inv', ← het w, he w, mul_inv_cancel_left] at h1
  change z₂.val.val w = (g * g'⁻¹)⁻¹ * z₁.val.val w * w • (g * g'⁻¹)
  calc z₂.val.val w = g' * (g'⁻¹ * z₂.val.val w * w • g') * (w • g')⁻¹ := by group
    _ = g' * (g⁻¹ * z₁.val.val w * w • g) * (w • g')⁻¹ := by rw [← h1]
    _ = _ := by rw [smul_mul', smul_inv']; group

end Injective

end Langlands.Endoscopy.Rigid
