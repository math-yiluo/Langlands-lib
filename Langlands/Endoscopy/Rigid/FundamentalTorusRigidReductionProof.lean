import Langlands.Endoscopy.Rigid.FundamentalTorusStatement
import Langlands.Endoscopy.Rigid.QuotientMapProof
import Langlands.Endoscopy.Rigid.QuotientMapFibre
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # Kaletha's Corollary 3.7(2) from Kottwitz's Lemma 10.2

`fundamentalTorusRigidReduction` proves `FundamentalTorusRigidReductionStatement`: the
surjectivity of `H¹(Γ, S̄) → H¹(Γ, Ḡ)` gives the surjectivity of
`H¹(u → W, Z_S → S) → H¹(u → W, Z → G)` (`FundamentalTorusRigidReduction.surjective_schemeMap`). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

namespace FundamentalTorusRigidReduction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

local notation "𝔸" => CommAlgCat.of F K

/-- Kaletha's twisting argument in the proof of Corollary 3.7(2). -/
theorem surjective_schemeMap {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (W : UExtension F K) (hW : W.IsCanonical inv)
    (X : ReductiveObject F) (hX : X.IsValid K) (T : TorusObject F) (hT : T.IsValid K)
    (f : T.S.toGrp ⟶ X.G) (fbar : T.Sbar.toGrp ⟶ X.Gbar) (g : T.Z ⟶ X.Z)
    (hz : T.z ≫ f = g ≫ X.z) (hq : CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q)
    (hg : IsIso g)
    (hH1 : Function.Surjective (LocalDuality.mapContinuousH1
      (affinePointsTarget T.Sbar.toGrp fbar (CommAlgCat.of F K)) (affinePointsTarget_smul fbar))) :
    Function.Surjective (schemeMap W T.z X.z f g hz) := by
  have := QuotientMap.charZero_of_isLocalInvariant hinv
  have hG := hX.reductive
  have := hG.isAffineHom
  have := hG.smooth
  have hR := hT.isTorus.isConnectedReductive_of_fieldSplitting
  have := hR.isAffineHom
  have := hR.smooth
  have := hT.mono
  have := hX.mono
  -- the maps on `K`-points
  set fK := affinePointsTarget T.S.toGrp f 𝔸 with hfK
  set zS := T.Z.affinePointsTarget T.z 𝔸 with hzS
  set zG := X.Z.affinePointsTarget X.z 𝔸 with hzG
  set gK := T.Z.affinePointsTarget g 𝔸 with hgK'
  set ginvK := X.Z.affinePointsTarget (CategoryTheory.inv g) 𝔸 with hginvK'
  set qG := X.G.affinePointsTarget X.q 𝔸 with hqG
  have hfKσ : ∀ (σ : K ≃ₐ[F] K) t, fK (σ • t) = σ • fK t := affinePointsTarget_smul f
  have hzSσ : ∀ (σ : K ≃ₐ[F] K) t, zS (σ • t) = σ • zS t := affinePointsTarget_smul T.z
  have hqGσ : ∀ (σ : K ≃ₐ[F] K) t, qG (σ • t) = σ • qG t := affinePointsTarget_smul X.q
  have hzK : ∀ t, fK (zS t) = zG (gK t) := by
    intro t
    have hh : T.z.hom.hom ≫ f.hom.hom = g.hom.hom ≫ X.z.hom.hom :=
      congrArg (fun φ => φ.hom.hom) hz
    change (t ≫ T.z.hom.hom) ≫ f.hom.hom = (t ≫ g.hom.hom) ≫ X.z.hom.hom
    rw [Category.assoc, Category.assoc, hh]
  have hqK : ∀ t, affinePointsTarget T.Sbar.toGrp fbar 𝔸
      (affinePointsTarget T.S.toGrp (CommGroupScheme.groupHom T.q) 𝔸 t) = qG (fK t) := by
    intro t
    have hh : (CommGroupScheme.groupHom T.q).hom.hom ≫ fbar.hom.hom =
        f.hom.hom ≫ X.q.hom.hom := congrArg (fun φ => φ.hom.hom) hq
    change (t ≫ (CommGroupScheme.groupHom T.q).hom.hom) ≫ fbar.hom.hom =
      (t ≫ f.hom.hom) ≫ X.q.hom.hom
    rw [Category.assoc, Category.assoc, hh]
  have hgK : ∀ m, gK (ginvK m) = m := by
    intro m
    change (m ≫ (CategoryTheory.inv g).hom.hom) ≫ g.hom.hom = m
    rw [Category.assoc, ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hginvK : ∀ t, ginvK (gK t) = t := by
    intro t
    change (t ≫ g.hom.hom) ≫ (CategoryTheory.inv g).hom.hom = t
    rw [Category.assoc, ← Grp.comp_hom_hom, IsIso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  have hzGinj : Function.Injective zG := QuotientMap.affinePointsTarget_injective X.z
  have hφinj : Function.Injective fun t => fK (zS t) := by
    intro a b h
    have h' : zG (gK a) = zG (gK b) := by rw [← hzK, ← hzK]; exact h
    rw [← hginvK a, hzGinj h', hginvK]
  have hcenZ : ∀ m, zG m ∈ Subgroup.center (X.G.affinePoints 𝔸) :=
    fun m => pointSubgroup_le_center hX.central ⟨m, rfl⟩
  have hTc : IsCentral T.z := fun _ _ _ _ _ => Commute.all _ _
  -- a cocycle `c` representing the given class
  intro x
  induction x using Quotient.inductionOn with
  | h c =>
  obtain ⟨s, ξ, hs, hps, -, -⟩ := id hW
  have hqZ : ∀ m ∈ pointSubgroup K X.z, qG m = 1 := fun m hm => (hX.ker m).mpr hm
  have hcong : ∀ {v w : W.carrier}, W.proj v = W.proj w →
      qG (c.val.val v) = qG (c.val.val w) :=
    fun h => quotient_cocycle_congr W _ hqZ c h
  -- the image `c₀` of `c` in `H¹(Γ, Ḡ)`, with a locally constant representative
  let c₀ : Cocycle (K ≃ₐ[F] K) (X.Gbar.affinePoints 𝔸) :=
    ⟨fun σ => qG (c.val.val (s σ)), fun σ τ => by
      dsimp only
      rw [hcong (v := s (σ * τ)) (w := s σ * s τ) (by rw [map_mul, hps, hps, hps]),
        c.val.property, map_mul, W.smul_def, hqGσ, hps]⟩
  have hc₀ : IsLocallyConstant c₀.val :=
    (c.property.1.comp_continuous hs).comp qG
  -- Kottwitz's Lemma 10.2 and Proposition 3.6 for `[Z_S → S]`
  obtain ⟨b, hb⟩ := hH1 ⟨Quotient.mk _ c₀, c₀, hc₀, rfl⟩
  obtain ⟨xS, hxS⟩ := (quotientMapStatement F K inv hinv W hW T.S.toGrp T.Z T.Sbar.toGrp T.z hTc
    hT.finite (CommGroupScheme.groupHom T.q) hT.surjective hT.ker).1 b
  obtain ⟨y, rfl⟩ := Quotient.exists_rep xS
  have hb' : LocalDuality.mapH1 (affinePointsTarget T.Sbar.toGrp fbar 𝔸)
      (affinePointsTarget_smul fbar) b.val = Quotient.mk _ c₀ := congrArg Subtype.val hb
  rw [← hxS] at hb'
  obtain ⟨kb, hkb⟩ := Quotient.exact hb'
  have hqSZ : ∀ m ∈ pointSubgroup K T.z,
      affinePointsTarget T.S.toGrp (CommGroupScheme.groupHom T.q) 𝔸 m = 1 :=
    fun m hm => (hT.ker m).mpr hm
  have hcw : ∀ w, qG (c.val.val w) = kb⁻¹ * qG (fK (y.val.val w)) * W.proj w • kb := by
    intro w
    rw [← hqK, ← hcong (hps (W.proj w)), ← quotient_cocycle_congr W _ hqSZ y
      (Function.surjInv_eq W.surjective_proj (W.proj w))]
    exact hkb (W.proj w)
  obtain ⟨k, hk⟩ : ∃ k, qG k = kb := hX.surjective kb
  subst hk
  -- `c(w) = β(w) e(w)` with `β(w) = k⁻¹ f(y(w)) w(k)` and `e(w) ∈ Z(K)`
  obtain ⟨β, hβ⟩ : ∃ β : W.carrier → X.G.affinePoints 𝔸,
      ∀ w, β w = k⁻¹ * fK (y.val.val w) * W.proj w • k := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : W.carrier → X.G.affinePoints 𝔸, ∀ w, c.val.val w = β w * e w :=
    ⟨fun w => (β w)⁻¹ * c.val.val w, fun w => by simp⟩
  have hqβ : ∀ w, qG (β w) = qG (c.val.val w) := by
    intro w
    rw [hβ, hcw, map_mul, map_mul, map_inv, hqGσ]
  have hemem : ∀ w, e w ∈ pointSubgroup K X.z := by
    intro w
    apply (hX.ker _).mp
    have h := congrArg qG (he w)
    rw [map_mul, ← hqβ w] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hcen : ∀ w, e w ∈ Subgroup.center (X.G.affinePoints 𝔸) :=
    fun w => pointSubgroup_le_center hX.central (hemem w)
  have hβc : ∀ v w, β (v * w) = β v * v • β w := by
    intro v w
    simp only [hβ, y.val.property, map_mul, W.smul_def, hfKσ, mul_smul, smul_mul', smul_inv']
    group
  -- `e = f ∘ z_S ∘ d` for a cocycle `d` with values in `Z_S(K)`
  have hdex : ∀ w, ∃ t, fK (zS t) = e w := by
    intro w
    obtain ⟨m, hm⟩ := hemem w
    exact ⟨ginvK m, by rw [hzK, hgK]; exact hm⟩
  choose d hd using hdex
  have hdc : ∀ v w, d (v * w) = d v * v • d w := by
    intro v w
    have key : β (v * w) * e (v * w) = β (v * w) * (e v * v • e w) := by
      rw [← he, c.val.property, he v, he w, smul_mul', hβc]
      have hc := (Subgroup.mem_center_iff.mp (hcen v)) (v • β w)
      rw [mul_assoc (β v) (e v), ← mul_assoc (e v), ← hc]
      group
    have h2 : e (v * w) = e v * v • e w := mul_left_cancel key
    apply hφinj
    show fK (zS (d (v * w))) = fK (zS (d v * v • d w))
    rw [map_mul, map_mul, hd, hd, h2, W.smul_def v (d w), hzSσ, hfKσ, hd, W.smul_def v (e w)]
  have hdlc : IsLocallyConstant d := by
    refine IsLocallyConstant.desc d (fun t => fK (zS t)) ?_ hφinj
    have : (fun t => fK (zS t)) ∘ d =
        fun w => (k⁻¹ * fK (y.val.val w) * W.proj w • k)⁻¹ * c.val.val w :=
      funext fun w => by
        change fK (zS (d w)) = _
        rw [hd, ← hβ, he, inv_mul_cancel_left]
    rw [this]
    exact ((((IsLocallyConstant.const k⁻¹).mul (y.property.1.comp fK)).mul
      ((QuotientMap.smul_isLocallyConstant X.G k).comp_continuous W.continuous_proj)).inv).mul
      c.property.1
  -- the twisted cocycle `y_S = y · z_S(d)` of `W` in `S(K)`
  have hzSW : ∀ (v : W.carrier) t, zS (v • t) = v • zS t := by
    intro v t
    rw [W.smul_def, W.smul_def, hzSσ]
  let yS : Cocycle W.carrier (affinePoints T.S.toGrp 𝔸) :=
    ⟨fun w => y.val.val w * zS (d w), fun v w => by
      dsimp only
      rw [y.val.property, hdc, map_mul, smul_mul', hzSW]
      exact mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨-, φc, ⟨ic, ψc, hψc⟩, hZc, hc⟩ := c.property
  obtain ⟨-, φy, -, hZy, hy⟩ := y.property
  have hψmem : ∀ t, ψc t ∈ pointSubgroup K X.z := by
    intro t
    obtain ⟨x, rfl⟩ := levelProjSurjective F K ic t
    have := hZc x
    rw [hψc] at this
    exact this
  let ψ' : LevelU ic →* affinePoints T.S.toGrp 𝔸 :=
    zS.comp (ginvK.comp
      ((MonoidHom.ofInjective hzGinj).symm.toMonoidHom.comp (ψc.codRestrict _ hψmem)))
  have hrig : IsRigidCocycle W (affinePoints T.S.toGrp 𝔸) (pointSubgroup K T.z) yS := by
    refine ⟨y.property.1.mul (hdlc.comp zS), ψ'.comp (levelProj ic), ⟨ic, ψ', rfl⟩,
      fun x => ⟨ginvK ((MonoidHom.ofInjective hzGinj).symm ⟨ψc (levelProj ic x), hψmem _⟩),
        rfl⟩, fun x => ?_⟩
    obtain ⟨a₀, ha₀⟩ := hZy x
    have hyx : y.val.val (W.incl x) = zS a₀ := by rw [hy, ← ha₀]
    have hcx : fK (zS a₀) ∈ Subgroup.center (X.G.affinePoints 𝔸) := by
      rw [hzK]; exact hcenZ (gK a₀)
    have hβx : β (W.incl x) = fK (zS a₀) := by
      rw [hβ, W.proj_incl, one_smul, hyx, mul_assoc,
        ← (Subgroup.mem_center_iff.mp hcx) k, inv_mul_cancel_left]
    have hR : fK (zS (ginvK ((MonoidHom.ofInjective hzGinj).symm
        ⟨ψc (levelProj ic x), hψmem _⟩))) = c.val.val (W.incl x) := by
      rw [hzK, hgK, MonoidHom.apply_ofInjective_symm, hc x, hψc]
      rfl
    change y.val.val (W.incl x) * zS (d (W.incl x)) =
      zS (ginvK ((MonoidHom.ofInjective hzGinj).symm ⟨ψc (levelProj ic x), hψmem _⟩))
    rw [hyx, ← map_mul]
    congr 1
    have hL : fK (zS (a₀ * d (W.incl x))) = c.val.val (W.incl x) := by
      rw [map_mul, map_mul, hd, ← hβx, he]
    exact hφinj (hL.trans hR.symm)
  -- the class of `c` is the image of the class of `y_S`
  refine ⟨Quotient.mk _ ⟨yS, hrig⟩, Quotient.sound ⟨k, fun w => ?_⟩⟩
  change c.val.val w = k⁻¹ * fK (y.val.val w * zS (d w)) * W.proj w • k
  rw [map_mul, hd, he w, hβ]
  have hc := (Subgroup.mem_center_iff.mp (hcen w)) (W.proj w • k)
  rw [mul_assoc (k⁻¹ * fK (y.val.val w)), hc]
  group

end FundamentalTorusRigidReduction

open FundamentalTorusRigidReduction in
/-- **Kaletha 2016, Corollary 3.7(2)**, from Kottwitz's Lemma 10.2
(`FundamentalTorusH1SurjectiveStatement`), by the twisting argument of
`FundamentalTorusRigidReduction.surjective_schemeMap`. -/
theorem fundamentalTorusRigidReduction : FundamentalTorusRigidReductionStatement.{u} := by
  intro hS F K _ _ _ _ inv hinv W hW X hX
  have hF : (∃ (v : ValuativeRel F) (t : TopologicalSpace F),
      @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ) := by
    cases hinv with
    | nonarchimedean v t hF h0 => exact Or.inl ⟨v, t, hF, h0⟩
    | archimedean hF => exact Or.inr hF
  obtain ⟨T, hT, f, fbar, g, hz, hq, hmax, hg, hH1⟩ := hS F K hF X hX
  exact ⟨T, hT, f, fbar, g, hz, hq, hmax, hg,
    surjective_schemeMap hinv W hW X hX T hT f fbar g hz hq hg hH1⟩

end Langlands.Endoscopy.Rigid
