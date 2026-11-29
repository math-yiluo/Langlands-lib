import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.KummerTorsor
import WeilConjectures.Mathlib.AlgebraicGeometry.Pullbacks

noncomputable section

universe u

open CategoryTheory Limits Polynomial

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {n : ℕ} {f : Γ(Y, ⊤)}

private abbrev kummerSecond (Y : Scheme.{u}) (n : ℕ) (f : Γ(Y, ⊤)) :
    Y.kummerCover n f ⟶ Spec (.of (KummerAlgebra Y n f)) :=
  pullback.snd Y.toSpecΓ (Spec.map (kummerStructureMap n f))

/-- The tautological root on the scheme of `n`-th roots of `f`. -/
def kummerRootSection (Y : Scheme.{u}) (n : ℕ) (f : Γ(Y, ⊤)) :
    Γ(Y.kummerCover n f, ⊤) :=
  (kummerSecond Y n f).appTop ((ΓSpecIso _).inv (AdjoinRoot.root _))

theorem kummerRootSection_pow (Y : Scheme.{u}) (n : ℕ) (f : Γ(Y, ⊤)) :
    kummerRootSection Y n f ^ n = (Y.kummerCoverπ n f).appTop f := by
  let r : KummerAlgebra Y n f := AdjoinRoot.root (X ^ n - C f)
  let φ := (ΓSpecIso (.of (KummerAlgebra Y n f))).inv ≫ (kummerSecond Y n f).appTop
  have hr : r ^ n = kummerStructureMap n f f := by
    have h := AdjoinRoot.eval₂_root (X ^ n - C f : Γ(Y, ⊤)[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  calc
    φ r ^ n = φ (r ^ n) := (map_pow φ.hom r n).symm
    _ = φ (kummerStructureMap n f f) := congrArg (fun a ↦ φ a) hr
    _ = (Y.kummerCoverπ n f).appTop f :=
      congrArg (fun a : Γ(Y, ⊤) ⟶ Γ(Y.kummerCover n f, ⊤) ↦ a f)
        (pullback_fst_toSpecΓ_appTop (kummerStructureMap n f)).symm

private theorem kummerLift_eval (g : X ⟶ Y) (r : Γ(X, ⊤)) (hr : r ^ n = g.appTop f) :
    (Polynomial.X ^ n - C f).eval₂ g.appTop.hom r = 0 := by
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
  exact hr

private def kummerLiftRingHom (g : X ⟶ Y) (r : Γ(X, ⊤)) (hr : r ^ n = g.appTop f) :
    CommRingCat.of (KummerAlgebra Y n f) ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (AdjoinRoot.lift g.appTop.hom r (kummerLift_eval g r hr))

private theorem kummerStructureMap_comp_liftRingHom (g : X ⟶ Y) (r : Γ(X, ⊤))
    (hr : r ^ n = g.appTop f) :
    kummerStructureMap n f ≫ kummerLiftRingHom g r hr = g.appTop :=
  CommRingCat.hom_ext (AdjoinRoot.lift_comp_of (kummerLift_eval g r hr))

/-- A root of `g^* f` gives a morphism to the root scheme over `g`. -/
def kummerCoverLift (g : X ⟶ Y) (r : Γ(X, ⊤)) (hr : r ^ n = g.appTop f) :
    X ⟶ Y.kummerCover n f :=
  pullback.lift g (X.toSpecΓ ≫ Spec.map (kummerLiftRingHom g r hr)) (by
    rw [Category.assoc, ← Spec.map_comp, kummerStructureMap_comp_liftRingHom]
    exact toSpecΓ_naturality g)

@[reassoc (attr := simp)]
theorem kummerCoverLift_comp_π (g : X ⟶ Y) (r : Γ(X, ⊤)) (hr : r ^ n = g.appTop f) :
    kummerCoverLift g r hr ≫ Y.kummerCoverπ n f = g :=
  pullback.lift_fst _ _ _

@[simp]
theorem kummerCoverLift_appTop_root (g : X ⟶ Y) (r : Γ(X, ⊤))
    (hr : r ^ n = g.appTop f) :
    (kummerCoverLift g r hr).appTop (kummerRootSection Y n f) = r := by
  rw [kummerRootSection, ← CommRingCat.comp_apply, ← Hom.comp_appTop]
  change (pullback.lift g _ _ ≫ pullback.snd Y.toSpecΓ
    (Spec.map (kummerStructureMap n f))).appTop _ = _
  rw [pullback.lift_snd, Hom.comp_appTop, CommRingCat.comp_apply,
    specMap_appTop_ΓSpecIso_inv, toSpecΓ_appTop, Iso.inv_hom_id_apply]
  exact AdjoinRoot.lift_root (kummerLift_eval g r hr)

/-- A map to a root scheme is determined by its base map and the pullback of its root. -/
theorem kummerCover_hom_ext {a b : X ⟶ Y.kummerCover n f}
    (hπ : a ≫ Y.kummerCoverπ n f = b ≫ Y.kummerCoverπ n f)
    (hr : a.appTop (kummerRootSection Y n f) = b.appTop (kummerRootSection Y n f)) :
    a = b := by
  apply pullback.hom_ext hπ
  apply ext_to_Spec
  let φ (v : X ⟶ Y.kummerCover n f) :=
    (ΓSpecIso _).inv ≫ (v ≫ kummerSecond Y n f).appTop
  change φ a = φ b
  have hbase (v : X ⟶ Y.kummerCover n f) :
      kummerStructureMap n f ≫ φ v = (v ≫ Y.kummerCoverπ n f).appTop := by
    simpa only [φ, Hom.comp_appTop, Category.assoc] using
      congrArg (fun c ↦ c ≫ v.appTop)
        (pullback_fst_toSpecΓ_appTop (kummerStructureMap n f)).symm
  have hbase' : (φ a).hom.comp (algebraMap Γ(Y, ⊤) (KummerAlgebra Y n f)) =
      (φ b).hom.comp (algebraMap Γ(Y, ⊤) (KummerAlgebra Y n f)) :=
    congrArg CommRingCat.Hom.hom
      ((hbase a).trans ((congrArg Hom.appTop hπ).trans (hbase b).symm))
  have hr' : (φ a).hom (AdjoinRoot.root _) = (φ b).hom (AdjoinRoot.root _) := hr
  exact CommRingCat.hom_ext (AdjoinRoot.ringHom_ext hbase' hr')

/-- The tautological root transforms by `ζ ^ m` under the root substitution `kummerVadd` over
the base. -/
theorem kummerVadd_appTop_root (ζ : Γ(Y, ⊤)) (hζ : ζ ^ n = 1) (m : ℕ) :
    (kummerVadd ζ hζ (f := f) m).appTop (kummerRootSection Y n f) =
      (Y.kummerCoverπ n f).appTop (ζ ^ m) * kummerRootSection Y n f := by
  let a := CommRingCat.ofHom (kummerAlgHom ζ hζ (f := f) m).toRingHom
  let s := kummerSecond Y n f
  let ρ := (ΓSpecIso (.of (KummerAlgebra Y n f))).inv
  let r : KummerAlgebra Y n f := AdjoinRoot.root _
  have hs : kummerVadd ζ hζ m ≫ s = s ≫ Spec.map a :=
    pullback.lift_snd _ _ _
  have hbase : s.appTop (ρ (algebraMap Γ(Y, ⊤) (KummerAlgebra Y n f) (ζ ^ m))) =
      (Y.kummerCoverπ n f).appTop (ζ ^ m) :=
    congrArg (fun t : Γ(Y, ⊤) ⟶ Γ(Y.kummerCover n f, ⊤) ↦ t (ζ ^ m))
      (pullback_fst_toSpecΓ_appTop (kummerStructureMap n f)).symm
  calc
    _ = (kummerVadd ζ hζ m ≫ s).appTop (ρ r) := rfl
    _ = (s ≫ Spec.map a).appTop (ρ r) :=
      congrArg (fun t : Y.kummerCover n f ⟶ Spec (.of (KummerAlgebra Y n f)) ↦
        t.appTop (ρ r)) hs
    _ = s.appTop (ρ (a r)) :=
      congrArg s.appTop.hom (specMap_appTop_ΓSpecIso_inv a r)
    _ = s.appTop (ρ (algebraMap Γ(Y, ⊤) (KummerAlgebra Y n f) (ζ ^ m) * r)) :=
      congrArg (fun t : KummerAlgebra Y n f ↦ s.appTop (ρ t)) (kummerAlgHom_root ζ hζ m)
    _ = s.appTop (ρ (algebraMap Γ(Y, ⊤) (KummerAlgebra Y n f) (ζ ^ m))) *
        s.appTop (ρ r) := map_mul (s.appTop.hom.comp ρ.hom) _ _
    _ = _ := congrArg (fun t : Γ(Y.kummerCover n f, ⊤) ↦ t * s.appTop (ρ r)) hbase

/-- Map from the root scheme of the pulled-back function to the original root scheme. -/
def kummerCoverMap (g : X ⟶ Y) (n : ℕ) (f : Γ(Y, ⊤)) :
    X.kummerCover n (g.appTop f) ⟶ Y.kummerCover n f :=
  kummerCoverLift (X.kummerCoverπ n (g.appTop f) ≫ g)
    (kummerRootSection X n (g.appTop f)) (kummerRootSection_pow X n (g.appTop f))

@[reassoc (attr := simp)]
theorem kummerCoverMap_comp_π (g : X ⟶ Y) (n : ℕ) (f : Γ(Y, ⊤)) :
    kummerCoverMap g n f ≫ Y.kummerCoverπ n f = X.kummerCoverπ n (g.appTop f) ≫ g :=
  kummerCoverLift_comp_π _ _ _

@[simp]
theorem kummerCoverMap_appTop_root (g : X ⟶ Y) (n : ℕ) (f : Γ(Y, ⊤)) :
    (kummerCoverMap g n f).appTop (kummerRootSection Y n f) =
      kummerRootSection X n (g.appTop f) :=
  kummerCoverLift_appTop_root _ _ _

/-- Kummer root schemes commute with arbitrary base change. -/
theorem isPullback_kummerCoverMap (g : X ⟶ Y) (n : ℕ) (f : Γ(Y, ⊤)) :
    IsPullback (kummerCoverMap g n f) (X.kummerCoverπ n (g.appTop f)) (Y.kummerCoverπ n f) g := by
  let lift (s : PullbackCone (Y.kummerCoverπ n f) g) :
      s.pt ⟶ X.kummerCover n (g.appTop f) :=
    kummerCoverLift s.snd (s.fst.appTop (kummerRootSection Y n f)) (by
      rw [← map_pow s.fst.appTop.hom, kummerRootSection_pow, ← CommRingCat.comp_apply,
        ← Hom.comp_appTop, s.condition]
      rfl)
  refine IsPullback.of_isLimit' ⟨kummerCoverMap_comp_π g n f⟩
    (PullbackCone.IsLimit.mk _ lift (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · apply kummerCover_hom_ext
    · simpa only [Category.assoc, kummerCoverMap_comp_π, lift, kummerCoverLift_comp_π_assoc]
        using s.condition.symm
    · simp only [Hom.comp_appTop, CommRingCat.comp_apply, kummerCoverMap_appTop_root,
        lift, kummerCoverLift_appTop_root]
  · exact kummerCoverLift_comp_π _ _ _
  · apply kummerCover_hom_ext
    · rw [hm₂]
      exact (kummerCoverLift_comp_π _ _ _).symm
    · simp only [lift, kummerCoverLift_appTop_root]
      have h := congrArg (fun a : s.pt ⟶ Y.kummerCover n f ↦
        a.appTop (kummerRootSection Y n f)) hm₁
      simpa only [Hom.comp_appTop, CommRingCat.comp_apply, kummerCoverMap_appTop_root] using h

/-- Base change transports the Kummer action using the pulled-back root of unity. -/
theorem kummerVadd_comp_kummerCoverMap (g : X ⟶ Y)
    (ζ : Γ(Y, ⊤)) (hζ : ζ ^ n = 1) (hζ' : g.appTop ζ ^ n = 1) (m : ℕ) :
    kummerVadd (g.appTop ζ) hζ' (f := g.appTop f) m ≫ kummerCoverMap g n f =
      kummerCoverMap g n f ≫ kummerVadd ζ hζ (f := f) m := by
  apply kummerCover_hom_ext
  · rw [Category.assoc, Category.assoc, kummerVadd_comp_π, kummerCoverMap_comp_π,
      ← Category.assoc, kummerVadd_comp_π]
  · simp only [Hom.comp_appTop, CommRingCat.comp_apply, kummerCoverMap_appTop_root,
      kummerVadd_appTop_root, map_mul]
    have h := congrArg (fun t : X.kummerCover n (g.appTop f) ⟶ Y ↦ t.appTop (ζ ^ m))
      (kummerCoverMap_comp_π g n f)
    simp only [Hom.comp_appTop, CommRingCat.comp_apply, map_pow g.appTop.hom] at h
    rw [h]

section Multiplication

variable {g : Γ(Y, ⊤)} (a : X ⟶ Y.kummerCover n f) (b : X ⟶ Y.kummerCover n g)
  (w : a ≫ Y.kummerCoverπ n f = b ≫ Y.kummerCoverπ n g)

/-- Multiply the roots specified by two maps over the same base map. -/
def kummerCoverMul : X ⟶ Y.kummerCover n (f * g) :=
  kummerCoverLift (a ≫ Y.kummerCoverπ n f)
    (a.appTop (kummerRootSection Y n f) * b.appTop (kummerRootSection Y n g)) (by
      rw [mul_pow, ← map_pow a.appTop.hom, ← map_pow b.appTop.hom,
        kummerRootSection_pow, kummerRootSection_pow]
      change (a ≫ Y.kummerCoverπ n f).appTop f * (b ≫ Y.kummerCoverπ n g).appTop g =
        (a ≫ Y.kummerCoverπ n f).appTop (f * g)
      rw [← w, map_mul])

@[reassoc (attr := simp)]
theorem kummerCoverMul_comp_π :
    kummerCoverMul a b w ≫ Y.kummerCoverπ n (f * g) = a ≫ Y.kummerCoverπ n f :=
  kummerCoverLift_comp_π _ _ _

@[simp]
theorem kummerCoverMul_appTop_root :
    (kummerCoverMul a b w).appTop (kummerRootSection Y n (f * g)) =
      a.appTop (kummerRootSection Y n f) * b.appTop (kummerRootSection Y n g) :=
  kummerCoverLift_appTop_root _ _ _

/-- The root product adds the two translation exponents. -/
theorem kummerCoverMul_vadd (ζ : Γ(Y, ⊤)) (hζ : ζ ^ n = 1) (i j : ℕ) :
    kummerCoverMul (a ≫ kummerVadd ζ hζ i) (b ≫ kummerVadd ζ hζ j)
        (by simpa only [Category.assoc, kummerVadd_comp_π] using w) =
      kummerCoverMul a b w ≫ kummerVadd ζ hζ (i + j) := by
  apply kummerCover_hom_ext
  · simp only [Category.assoc, kummerCoverMul_comp_π, kummerVadd_comp_π]
  · have h := congrArg (fun t : X ⟶ Y ↦ t.appTop (ζ ^ j)) w
    have hmul (x : Γ(Y, ⊤)) :=
      congrArg (fun t : X ⟶ Y ↦ t.appTop x) (kummerCoverMul_comp_π a b w)
    simp only [Hom.comp_appTop, CommRingCat.comp_apply] at h hmul
    simp only [kummerCoverMul_appTop_root, Hom.comp_appTop, CommRingCat.comp_apply,
      kummerVadd_appTop_root, map_mul]
    simp only [← h, pow_add, map_mul, hmul]
    ac_rfl

end Multiplication

section Reciprocal

variable (Y) (n) [NeZero n] (f₀ : Γ(Y, ⊤)ˣ)

/-- The tautological root of a unit, viewed as a unit. -/
def kummerRootUnit : Γ(Y.kummerCover n (f₀ : Γ(Y, ⊤)), ⊤)ˣ :=
  ((isUnit_pow_iff (NeZero.ne n)).mp
    (kummerRootSection_pow Y n (f₀ : Γ(Y, ⊤)) ▸ f₀.isUnit.map
      (Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))).appTop.hom)).unit

@[simp]
theorem coe_kummerRootUnit :
    ↑(kummerRootUnit Y n f₀) = kummerRootSection Y n (f₀ : Γ(Y, ⊤)) :=
  IsUnit.unit_spec _

theorem kummerRootUnit_pow :
    kummerRootUnit Y n f₀ ^ n =
      Units.map (Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))).appTop.hom.toMonoidHom f₀ := by
  apply Units.ext
  change (↑(kummerRootUnit Y n f₀) : Γ(Y.kummerCover n (f₀ : Γ(Y, ⊤)), ⊤)) ^ n =
    (Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))).appTop (f₀ : Γ(Y, ⊤))
  rw [coe_kummerRootUnit, kummerRootSection_pow]

/-- Inversion of the tautological root identifies it with a root of `f₀⁻¹`. -/
def kummerCoverInv :
    Y.kummerCover n (f₀ : Γ(Y, ⊤)) ⟶ Y.kummerCover n (↑f₀⁻¹ : Γ(Y, ⊤)) :=
  kummerCoverLift (Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))) (↑(kummerRootUnit Y n f₀)⁻¹) (by
    have h : (kummerRootUnit Y n f₀)⁻¹ ^ n =
        Units.map (Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))).appTop.hom.toMonoidHom f₀⁻¹ := by
      rw [inv_pow, kummerRootUnit_pow, map_inv]
    exact congrArg Units.val h)

@[reassoc (attr := simp)]
theorem kummerCoverInv_comp_π :
    kummerCoverInv Y n f₀ ≫ Y.kummerCoverπ n (↑f₀⁻¹ : Γ(Y, ⊤)) =
      Y.kummerCoverπ n (f₀ : Γ(Y, ⊤)) :=
  kummerCoverLift_comp_π _ _ _

@[simp]
theorem kummerCoverInv_appTop_root :
    (kummerCoverInv Y n f₀).appTop (kummerRootSection Y n (↑f₀⁻¹ : Γ(Y, ⊤))) =
      ↑(kummerRootUnit Y n f₀)⁻¹ :=
  kummerCoverLift_appTop_root _ _ _

/-- Inverting a root negates the translation index in `ZMod n`. -/
theorem kummerCoverInv_vadd (ζ : Γ(Y, ⊤)) (hζ : ζ ^ n = 1) (i : ZMod n) :
    kummerVadd ζ hζ (f := (f₀ : Γ(Y, ⊤))) i.val ≫ kummerCoverInv Y n f₀ =
      kummerCoverInv Y n f₀ ≫ kummerVadd ζ hζ (f := (↑f₀⁻¹ : Γ(Y, ⊤))) (-i).val := by
  apply kummerCover_hom_ext
  · simp only [Category.assoc, kummerCoverInv_comp_π, kummerVadd_comp_π]
  · let z := (IsUnit.of_pow_eq_one hζ (NeZero.ne n)).unit
    have hz : (↑z : Γ(Y, ⊤)) = ζ := IsUnit.unit_spec _
    have hzn : z ^ n = 1 := by
      apply Units.ext
      change (↑z : Γ(Y, ⊤)) ^ n = 1
      rw [hz, hζ]
    have hneg : z ^ (-i).val = (z ^ i.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, pow_eq_pow_mod _ hzn, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero,
        pow_zero]
    let r := kummerRootUnit Y n f₀
    let p := Y.kummerCoverπ n (f₀ : Γ(Y, ⊤))
    let σ := kummerVadd ζ hζ (f := (f₀ : Γ(Y, ⊤))) i.val
    have hv : Units.map σ.appTop.hom.toMonoidHom r =
        Units.map p.appTop.hom.toMonoidHom (z ^ i.val) * r := by
      apply Units.ext
      change σ.appTop (↑r) = p.appTop ((↑z : Γ(Y, ⊤)) ^ i.val) * ↑r
      dsimp only [r]
      rw [coe_kummerRootUnit, hz]
      exact kummerVadd_appTop_root ζ hζ i.val
    have hi : Units.map σ.appTop.hom.toMonoidHom r⁻¹ =
        Units.map p.appTop.hom.toMonoidHom (z ^ (-i).val) * r⁻¹ := by
      rw [map_inv, hv, mul_inv, hneg, map_inv]
    have h := congrArg Units.val hi
    change σ.appTop (↑r⁻¹) = p.appTop ((↑z : Γ(Y, ⊤)) ^ (-i).val) * ↑r⁻¹ at h
    rw [hz] at h
    have hb := congrArg (fun t : Y.kummerCover n (f₀ : Γ(Y, ⊤)) ⟶ Y ↦
      t.appTop (ζ ^ (-i).val)) (kummerCoverInv_comp_π Y n f₀)
    simp only [Hom.comp_appTop, CommRingCat.comp_apply] at hb
    simp only [Hom.comp_appTop, CommRingCat.comp_apply, kummerCoverInv_appTop_root,
      kummerVadd_appTop_root, map_mul, hb]
    exact h

end Reciprocal

end AlgebraicGeometry.Scheme
