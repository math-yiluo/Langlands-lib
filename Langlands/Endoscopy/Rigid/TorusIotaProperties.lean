import Langlands.Endoscopy.Rigid.TorusIotaMap

/-! # Properties of the map `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

The map `iotaMap` of `Langlands.Endoscopy.Rigid.TorusIotaMap` is additive, natural in
`[Z → S]`, its restriction to `u` corresponds to `ȳ` at every admissible level (it lifts
Kaletha's map (4.2)), and for `Z = 1` it is the inflation of the Tate–Nakayama class `c ∪ λ`
(Kaletha, *Rigid inner forms of real and p-adic groups*, §4.6, proof of Theorem 4.8). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit Transgression ProfiniteCohomology GaloisCohomology
  ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section PairLevel

variable [IsGalois F K]

/-- A common level `(EE'/F, [EE' : F] n n')` above two levels. -/
def pairLevel (i j : Level F K) : Level F K :=
  boundedLevel (i.subgroup ⊓ j.subgroup) (i.order * j.order)

theorem pairLevel_order (i j : Level F K) :
    ((pairLevel i j).order : ℕ) = Nat.card (pairLevel i j).Quot * ((i.order : ℕ) * (j.order : ℕ)) :=
  rfl

theorem le_pairLevel_left (i j : Level F K) : i ≤ pairLevel i j :=
  ⟨fun _ hx => hx.1, by rw [pairLevel_order]; exact (dvd_mul_right _ _).mul_left _⟩

theorem le_pairLevel_right (i j : Level F K) : j ≤ pairLevel i j :=
  ⟨fun _ hx => hx.2, by rw [pairLevel_order]; exact (dvd_mul_left _ _).mul_left _⟩

theorem smul_combination {M : Type*} [AddCommGroup M] (c na nb ca cb : ℕ) (hna : 0 < na)
    (hnb : 0 < nb) (x y : M) :
    c • ((nb * ca) • x + (na * cb) • y) =
      ((c * (na * nb)) / na) • (ca • x) + ((c * (na * nb)) / nb) • (cb • y) := by
  have e1 : c * (na * nb) / na = c * nb := by
    rw [show c * (na * nb) = na * (c * nb) by ring]
    exact Nat.mul_div_cancel_left _ hna
  have e2 : c * (na * nb) / nb = c * na := by
    rw [show c * (na * nb) = nb * (c * na) by ring]
    exact Nat.mul_div_cancel_left _ hnb
  rw [e1, e2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> ring

end PairLevel

section Properties

variable [IsSepClosure F K] [CharZero F] {W : UExtension F K} (D : W.SectionDatum)

namespace IotaDatum

variable {D} {X : TorusObject F} {a b : YbarPlusTor (K := K) X.q}

omit [CharZero F] in
theorem pairLevel_smul_eq (da : IotaDatum D X a) (db : IotaDatum D X b) :
    Nat.card (pairLevel da.level db.level).Quot •
        (((db.level.order : ℕ) * Nat.card da.level.Quot) • da.mu +
          ((da.level.order : ℕ) * Nat.card db.level.Quot) • db.mu) =
      (((pairLevel da.level db.level).order : ℕ) / (da.level.order : ℕ)) • da.lam +
        (((pairLevel da.level db.level).order : ℕ) / (db.level.order : ℕ)) • db.lam := by
  rw [pairLevel_order, lam_def, lam_def]
  exact smul_combination _ _ _ _ _ da.level.order.pos db.level.order.pos _ _

/-- A datum for `a + b` at the common level, from data for `a` and `b`. -/
def add (da : IotaDatum D X a) (db : IotaDatum D X b)
    (α : (K ≃ₐ[F] K) → LevelMaps (pairLevel da.level db.level)) (hlc : IsLocallyConstant α)
    (hα : D.IsLevelSplitting (pairLevel da.level db.level) α) : IotaDatum D X (a + b) where
  level := pairLevel da.level db.level
  ybar := da.ybar + db.ybar
  mu := ((db.level.order : ℕ) * Nat.card da.level.Quot) • da.mu +
    ((da.level.order : ℕ) * Nat.card db.level.Quot) • db.mu
  mk_ybar := by
    change Submodule.Quotient.mk (da.ybar + db.ybar) = a.val + b.val
    rw [Submodule.Quotient.mk_add]
    exact congrArg₂ (· + ·) da.mk_ybar db.mk_ybar
  fixed σ hσ m := da.fixed σ ((le_pairLevel_left da.level db.level).1 hσ) m
  normZero := isLevelNormZero_add
    (isLevelNormZero_nsmul (isLevelNormZero_of_le (le_pairLevel_left _ _) da.isLevelFixed_mu
      da.normZero) _)
    (isLevelNormZero_nsmul (isLevelNormZero_of_le (le_pairLevel_right _ _) db.isLevelFixed_mu
      db.normZero) _)
  latticeMap_eq := by
    rw [pairLevel_smul_eq, map_add, da.latticeMap_scaled (le_pairLevel_left _ _),
      db.latticeMap_scaled (le_pairLevel_right _ _), smul_add]
  splitting := α
  isLocallyConstant := hlc
  isLevelSplitting := hα

end IotaDatum

/-- `ι` is additive. -/
theorem iotaMap_add
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) (a b : YbarPlusTor (K := K) X.q) :
    iotaMap D hspl X hX (a + b) = iotaMap D hspl X hX a * iotaMap D hspl X hX b := by
  obtain ⟨da⟩ := nonempty_iotaDatum D hspl hX a
  obtain ⟨db⟩ := nonempty_iotaDatum D hspl hX b
  obtain ⟨α, hlc, hα⟩ := hspl (pairLevel da.level db.level)
  have hLa := le_pairLevel_left da.level db.level
  have hLb := le_pairLevel_right da.level db.level
  rw [iotaMap_eq D hspl hX (da.add db α hlc hα), iotaMap_eq D hspl hX da,
    iotaMap_eq D hspl hX db,
    da.toClass_eq_levelCocycle hX hLa rfl (da.isLevelFixed_scaled hLa)
      (da.isLevelNormZero_scaled hLa)
      (levelHom_mem_pointSubgroup X hX _ _ (da.latticeMap_scaled hLa)) hlc hα,
    db.toClass_eq_levelCocycle hX hLb rfl (db.isLevelFixed_scaled hLb)
      (db.isLevelNormZero_scaled hLb)
      (levelHom_mem_pointSubgroup X hX _ _ (db.latticeMap_scaled hLb)) hlc hα]
  have hsumAB := isLevelNormZero_add (da.isLevelNormZero_scaled hLa)
    (db.isLevelNormZero_scaled hLb)
  have hqAB : latticeMap X.q
      ((((pairLevel da.level db.level).order : ℕ) / (da.level.order : ℕ)) • da.lam +
        (((pairLevel da.level db.level).order : ℕ) / (db.level.order : ℕ)) • db.lam) =
      ((pairLevel da.level db.level).order : ℤ) • (da.ybar + db.ybar) := by
    rw [map_add, da.latticeMap_scaled hLa, db.latticeMap_scaled hLb, smul_add]
  calc (da.add db α hlc hα).toClass hX =
      RigidH1.mk W (levelCocycle D _ _ (fun σ hσ => da.fixed σ (hLa.1 hσ) _) hsumAB _
        (levelHom_mem_pointSubgroup X hX _ hsumAB hqAB) α hlc hα) :=
        congrArg (RigidH1.mk W)
          (levelCocycle_congr_lam D (IotaDatum.pairLevel_smul_eq da db) _ _ _ _ _ _ _ hlc hα)
    _ = _ := levelCocycle_mk_add D _ _ _ _ _ _ _ _ _ _ hlc hα

/-- `ι` lifts Kaletha's map (4.2): the restriction to `u` of a representative of `ι(y)`
corresponds to `ȳ` at every level satisfying the hypotheses of `CorrespondsAt`. -/
theorem iotaMap_lifts
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q)
    (ybar' : Ylat F K X.Sbar) (i' : Level F K) (hy : YbarPlus.mk X.q ybar' = y.val)
    (hfix : ∀ σ : K ≃ₐ[F] K, σ ∈ (i'.subgroup : Subgroup (K ≃ₐ[F] K)) →
      LocalDuality.torusAction F K X.Sbar σ ybar' = ybar')
    (hnorm : ∑ τ : i'.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) ybar' = 0)
    (hrange : (i'.order : ℤ) • ybar' ∈ LinearMap.range (latticeMap (K := K) X.q))
    (zc : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z))
    (hzc : RigidH1.mk W zc = iotaMap D hspl X hX y) :
    CorrespondsAt X.q i' ybar' (restrictCocycle W zc) := by
  obtain ⟨d⟩ := nonempty_iotaDatum D hspl hX y
  rw [iotaMap_eq D hspl hX d] at hzc
  have hres : restrictCocycle W zc = levelHom d.level d.lam d.isLevelNormZero_lam := by
    rw [restrictCocycle_congr W (fun g _ => Subgroup.mem_center_iff.mpr fun h => mul_comm h g)
      (Quotient.exact hzc)]
    exact restrictCocycle_levelCocycle D _ _ _ _ _ _ _ _ _
  obtain ⟨lam', hlam'⟩ := hrange
  have hfix' : IsLevelFixed i' lam' := fun σ hσ => hX.latticeMap_injective (by
    rw [← torusAction_latticeMap, hlam', map_zsmul, hfix σ hσ])
  have hsum' : IsLevelNormZero i' lam' := by
    unfold IsLevelNormZero
    apply hX.latticeMap_injective
    rw [map_sum, map_zero]
    simp only [← torusAction_latticeMap, hlam', map_zsmul, ← Finset.smul_sum, hnorm, smul_zero]
  rw [hres]
  suffices e : levelHom d.level d.lam d.isLevelNormZero_lam = levelHom i' lam' hsum' by
    rw [e]
    exact correspondsAt_levelHom X.q i' hfix hnorm hfix' hsum' hlam'
  have h₁ := Level.le_sup_left d.level i'
  have h₂ := Level.le_sup_right d.level i'
  have hs₂ : IsLevelNormZero (d.level.sup i')
      ((((d.level.sup i').order : ℕ) / (i'.order : ℕ)) • lam') :=
    isLevelNormZero_nsmul (isLevelNormZero_of_le h₂ hfix' hsum') _
  rw [← levelHom_transition h₁ d.isLevelFixed_lam d.isLevelNormZero_lam
      (d.isLevelNormZero_scaled h₁), ← levelHom_transition h₂ hfix' hsum' hs₂]
  have hmem : ybar' - d.ybar ∈ augmentationImage (K := K) X.q :=
    (Submodule.Quotient.eq _).mp (hy.trans d.mk_ybar.symm)
  obtain ⟨m, hm⟩ := augmentationImage_le_range X.q hmem
  have e3 : (((d.level.sup i').order : ℕ) / (i'.order : ℕ)) • lam' =
      (((d.level.sup i').order : ℕ) / (d.level.order : ℕ)) • d.lam +
        ((d.level.sup i').order : ℤ) • m := by
    apply hX.latticeMap_injective
    rw [map_add, map_nsmul, hlam', order_div_smul h₂, d.latticeMap_scaled h₁, map_zsmul, hm,
      smul_sub]
    abel
  rw [levelHom_congr e3 hs₂ (e3 ▸ hs₂), levelHom_add_order_zsmul (d.isLevelNormZero_scaled h₁)]

/-- For `Z(K) = 1`, `ι(y)` is the inflation of the Tate–Nakayama class `c ∪ λ` of a
fundamental cocycle `c` of a field splitting `S`. -/
theorem iotaMap_tateNakayama
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hD : D.HasCanonicalClass inv)
    {X : TorusObject F} (hX : X.IsValid K) (hZ : pointSubgroup K X.z = ⊥)
    (y : YbarPlusTor (K := K) X.q) (lam : Ylat F K X.S)
    (hy : YbarPlus.mk X.q (latticeMap X.q lam) = y.val)
    (i : Level F K) (c : i.Quot → i.Quot → Kˣ) (hc : IsFundamentalCocycle inv i c)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m) :
    ∃ x : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
      (∃ zc : Cocycle (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
        zc.val = tateNakayamaCochain i c lam ∧ Quotient.mk _ zc = x.val) ∧
      iotaMap D hspl X hX y = schemeInflation W X.z x := by
  have hc' : IsFundamentalCocycle inv (⟨i.subgroup, i.card⟩ : Level F K) c := hc
  obtain ⟨α, hlc, hα, hpow⟩ := exists_isLevelSplitting_of_isFundamentalCocycle hinv D hD _ hc'
  have hnorm : IsLevelNormZero (⟨i.subgroup, i.card⟩ : Level F K) lam := by
    obtain ⟨k, hk0, hmem⟩ := exists_nsmul_mem_augmentationImage X.q y hy
    rw [augmentationImage_eq_map] at hmem
    obtain ⟨m, hm, hqm⟩ := hmem
    have hkm : m = (k : ℤ) • lam := hX.latticeMap_injective (by rw [hqm, map_zsmul])
    have h0 := isLevelNormZero_of_mem_span (i := (⟨i.subgroup, i.card⟩ : Level F K)) hY hm
    rw [hkm] at h0
    unfold IsLevelNormZero at h0 ⊢
    simp only [map_zsmul, ← Finset.smul_sum] at h0
    exact ylat_smul_injective hX.isTorus (n := (k : ℤ)) (by exact_mod_cast hk0.ne')
      (h0.trans (smul_zero _).symm)
  let d : IotaDatum D X y := ⟨⟨i.subgroup, i.card⟩, latticeMap X.q lam, lam, hy, hY, hnorm,
    by rw [map_nsmul, ← natCast_zsmul]; rfl, α, hlc, hα⟩
  rw [iotaMap_eq D hspl hX d]
  have hφ : (levelInvariantHom d.level d.lam d.isLevelFixed_lam d.isLevelNormZero_lam
      (pointSubgroup K X.z) (d.levelHom_mem hX)).val = 1 := by
    refine MonoidHom.ext fun x => ?_
    have hx := d.levelHom_mem hX x
    rw [hZ] at hx
    exact Subgroup.mem_bot.mp hx
  have hb := isSplitting_levelEval D d.isLevelFixed_lam d.isLevelNormZero_lam hα
  have hlcb : IsLocallyConstant fun σ => levelEval d.level d.lam (α σ) := hlc.comp _
  have hval : ∀ σ, levelEval d.level d.lam (α σ) = tateNakayamaCochain i c lam σ := fun σ => by
    rw [IotaDatum.lam_def, levelEval_nsmul,
      show α σ ^ Nat.card d.level.Quot = fundamentalMaps d.level c σ from hpow σ]
    exact levelEval_fundamentalMaps (j := (⟨i.subgroup, i.card⟩ : Level F K)) hY c lam σ
  refine ⟨⟨Quotient.mk _ ⟨_, IsSplitting.cocycle D hφ hb⟩, ⟨_, IsSplitting.cocycle D hφ hb⟩,
    hlcb, rfl⟩, ⟨⟨_, IsSplitting.cocycle D hφ hb⟩, funext hval, rfl⟩, ?_⟩
  show d.toClass hX = inflation W _
  rw [inflation_eq_mk (W := W) _ ⟨_, IsSplitting.cocycle D hφ hb⟩ hlcb rfl]
  exact sectionCocycle_eq_inflation D _ hφ hlcb hb

/-- `ι` is natural for morphisms of `𝒯`. -/
theorem iotaMap_natural
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X X' : TorusObject F} (hX : X.IsValid K) (hX' : X'.IsValid K)
    (f : X.S ⟶ X'.S) (fbar : X.Sbar ⟶ X'.Sbar) (g : X.Z ⟶ X'.Z)
    (hz : X.z ≫ CommGroupScheme.groupHom f = g ≫ X'.z) (hq : X.q ≫ fbar = f ≫ X'.q)
    (y : YbarPlusTor (K := K) X.q) (y' : YbarPlusTor (K := K) X'.q) (ybar : Ylat F K X.Sbar)
    (hy : YbarPlus.mk X.q ybar = y.val) (hy' : YbarPlus.mk X'.q (latticeMap fbar ybar) = y'.val) :
    iotaMap D hspl X' hX' y' =
      schemeMap W X.z X'.z (CommGroupScheme.groupHom f) g hz (iotaMap D hspl X hX y) := by
  obtain ⟨N', hN'⟩ := exists_openNormalSubgroup_fixing (K := K) X'.S hX'.isTorus
  obtain ⟨d, hdy, hle⟩ := exists_iotaDatum D hspl hX y hy N'
  have hq' : ∀ v : Ylat F K X.S, latticeMap X'.q (latticeMap f v) = latticeMap fbar (latticeMap X.q v) :=
    fun v => by rw [← latticeMap_comp_apply, ← hq, latticeMap_comp_apply]
  let d' : IotaDatum D X' y' := ⟨d.level, latticeMap fbar d.ybar, latticeMap f d.mu,
    by rw [hdy]; exact hy', fun σ hσ m => hN' σ (hle hσ) m,
    isLevelNormZero_latticeMap f d.normZero,
    by rw [← map_nsmul, hq', d.latticeMap_eq, map_zsmul],
    d.splitting, d.isLocallyConstant, d.isLevelSplitting⟩
  rw [iotaMap_eq D hspl hX' d', iotaMap_eq D hspl hX d]
  have hfZ : ∀ g' ∈ pointSubgroup K X.z,
      affinePointsTarget X.S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) g' ∈
        pointSubgroup K X'.z := by
    rintro _ ⟨x, rfl⟩
    refine ⟨X.Z.affinePointsTarget g (CommAlgCat.of F K) x, ?_⟩
    have hh : X.z.hom.hom ≫ (CommGroupScheme.groupHom f).hom.hom = g.hom.hom ≫ X'.z.hom.hom :=
      congrArg (fun φ => φ.hom.hom) hz
    change (x ≫ g.hom.hom) ≫ X'.z.hom.hom = (x ≫ X.z.hom.hom) ≫ (CommGroupScheme.groupHom f).hom.hom
    rw [Category.assoc, Category.assoc, hh]
  have hsum' : IsLevelNormZero d.level (latticeMap f d.lam) :=
    isLevelNormZero_latticeMap f d.isLevelNormZero_lam
  have hZ' : ∀ x, levelHom d.level (latticeMap f d.lam) hsum' x ∈ pointSubgroup K X'.z :=
    levelHom_mem_pointSubgroup X' hX' d.level hsum'
      (by rw [hq', d.latticeMap_lam, map_zsmul])
  have e := map_levelCocycle D f hfZ d.level d.isLevelFixed_lam d.isLevelNormZero_lam
    (d.levelHom_mem hX) hsum' hZ' d.isLocallyConstant d.isLevelSplitting
  change _ = RigidH1.map W _ _ hfZ (d.toClass hX)
  exact (congrArg (RigidH1.mk W) (levelCocycle_congr_lam D (map_nsmul (latticeMap f) _ _).symm
    _ _ _ _ _ _ _ d.isLocallyConstant d.isLevelSplitting)).trans e.symm

end Properties

end Langlands.Endoscopy.Rigid
