import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverUniqueness
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergRootBaseChange
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneTorusCocycle
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.SplitExistence.SteinbergPoints

/-! # Algebraic identities in the `n`-fold cover of a split reductive group

* `SteinbergGroup.rootGenerator_mul_opposite`, `FullSteinbergGroup.rootGenerator_mul_opposite`:
  the rank-one exchange `x_α(c) x_{-α}(b) = x_{-α}(b / w) · h_α(w / b) h_α(1 / b)⁻¹ · x_α(c / w)`
  for `b ≠ 0` and `w = 1 + bc ≠ 0`, the Bruhat decomposition of `[[1 + cb, c], [b, 1]]` in `SL₂`.
* `SplitK2Cover.exists_conj_rootPoint`: the Weyl point `n_i = x_i(1) x_{-i}(-1) x_i(1)`
  of a simple root conjugates `x_j(s)` to `x_{s_i j}(± s)` in `G(k)`, by mapping
  `exists_map_steinbergW_conj` along the derived cover.
* In the `n`-fold cover `Cover hζ S` over a nonarchimedean local field:
  - `eq_of_additive`: two additive maps `F → Cover hζ S` over the same map to `G(F)` are equal;
  - `exists_conj_rootLift`: the lift `ñ_i` of `n_i` conjugates `x̃_j(s)` to `x̃_{s_i j}(± s)`;
  - `sectionLift_mul_of_mem_left`, `sectionLift_mul_of_mem_right`: the distinguished section
    `t ↦ (1, t)` of the torus cover is multiplicative when one factor is an `n`-th power;
  - `torusLift_conj_rootLift`: torus elements scale the parameters of root lifts by the root;
  - `exists_steinbergLift_torusWord`: the image of the torus word `h_i(a)`;
  - `rootLift_mul_opposite`: the rank-one exchange in the cover when `1 + bc` is the `n`-th power
    of a unit in `Fˣ`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory

/-! ### The rank-one exchange in a Steinberg group -/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

variable {F ι : Type*} [Field F] (D : SteinbergPresentationData ι)

private theorem root_neg' (α : ι) (t : F) :
    rootGenerator D α (-t) = (rootGenerator D α t)⁻¹ := by
  have hadd := (rootGenerator_satisfiesSteinbergRelations (F := F) D).1
  have hzero : rootGenerator D α (0 : F) = 1 := by
    apply mul_left_cancel (a := rootGenerator D α (0 : F))
    rw [hadd, add_zero, mul_one]
  apply eq_inv_of_mul_eq_one_right
  rw [hadd, add_neg_cancel, hzero]

/-- **The rank-one exchange.** In a Steinberg group of the rank-one branch, for `b ≠ 0` and
`w = 1 + bc ≠ 0`,
`x_α(c) x_{-α}(b) = x_{-α}(b / w) · h_α(w / b) h_α(1 / b)⁻¹ · x_α(c / w)`, where `h_α` is the
torus word. This is the Bruhat decomposition of `[[1 + cb, c], [b, 1]]` in `SL₂`. -/
theorem rootGenerator_mul_opposite (hRank : D.rank = .one) (α : ι) {b c : F} (hb : b ≠ 0)
    (hw : 1 + b * c ≠ 0) :
    rootGenerator D α c * rootGenerator D (D.opposite α) b =
      rootGenerator D (D.opposite α) (b / (1 + b * c)) *
        (torusWord D α (Units.mk0 ((1 + b * c) / b) (div_ne_zero hw hb)) *
          (torusWord D α (Units.mk0 b⁻¹ (inv_ne_zero hb)))⁻¹) *
        rootGenerator D α (c / (1 + b * c)) := by
  have hadd := (rootGenerator_satisfiesSteinbergRelations (F := F) D).1
  set a : Fˣ := Units.mk0 ((1 + b * c) / b) (div_ne_zero hw hb) with ha
  set v : Fˣ := Units.mk0 b⁻¹ (inv_ne_zero hb) with hv
  have hav : (a : F) = (1 + b * c) / b := rfl
  have hvv : (v : F) = b⁻¹ := rfl
  -- `x_{-α}(b) = x_α(1/b) w_α(-1/b) x_α(1/b)`
  have h1 : rootGenerator D (D.opposite α) b =
      rootGenerator D α b⁻¹ * weylWord D α (-v) * rootGenerator D α b⁻¹ := by
    simp only [weylWord, SteinbergPresentationData.weylWord, Units.val_neg, hvv, inv_neg,
      inv_inv, neg_neg, root_neg']
    group
  -- `x_α(a) = x_{-α}(1/a) w_α(a) x_{-α}(1/a)`
  have h3 : rootGenerator D α (a : F) =
      rootGenerator D (D.opposite α) (a : F)⁻¹ * weylWord D α a *
        rootGenerator D (D.opposite α) (a : F)⁻¹ := by
    have he := weylWord_opposite D hRank α (-a⁻¹)
    rw [inv_neg, inv_inv, neg_neg] at he
    rw [← he]
    simp only [weylWord, SteinbergPresentationData.weylWord, D.opposite_involutive α,
      Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg, root_neg']
    group
  -- `x_{-α}(z) w_α(t) = w_α(t) x_α(-t² z)`
  have h4 : ∀ (t : Fˣ) (z : F), rootGenerator D (D.opposite α) z * weylWord D α t =
      weylWord D α t * rootGenerator D α (-((t : F) ^ 2) * z) := by
    intro t z
    have he := conj_weylWord_opposite_rootGenerator D hRank α (-t) z
    rw [weylWord_neg, MulAut.conj_apply, inv_inv, Units.val_neg, neg_sq] at he
    rw [← he]
    group
  -- `w_α(a) w_α(-1/b) = h_α(a) h_α(1/b)⁻¹`
  have h6 : weylWord D α a * weylWord D α (-v) =
      torusWord D α a * (torusWord D α v)⁻¹ := by
    simp only [torusWord, SteinbergPresentationData.torusWord]
    change weylWord D α a * weylWord D α (-v) =
      weylWord D α a * weylWord D α (-1) * (weylWord D α v * weylWord D α (-1))⁻¹
    rw [weylWord_neg D α v, weylWord_neg D α 1]
    group
  have hsum : c + b⁻¹ = (a : F) := by
    rw [hav]
    field_simp
    ring
  have hinv : (a : F)⁻¹ = b / (1 + b * c) := by
    rw [hav, inv_div]
  have hlast : -((((-v : Fˣ) : F)) ^ 2) * (a : F)⁻¹ + b⁻¹ = c / (1 + b * c) := by
    rw [Units.val_neg, neg_sq, hvv, hinv]
    field_simp
    ring
  calc rootGenerator D α c * rootGenerator D (D.opposite α) b
      = (rootGenerator D α c * rootGenerator D α b⁻¹) * weylWord D α (-v) *
          rootGenerator D α b⁻¹ := by rw [h1]; group
    _ = rootGenerator D (D.opposite α) (a : F)⁻¹ * weylWord D α a *
          (rootGenerator D (D.opposite α) (a : F)⁻¹ * weylWord D α (-v)) *
          rootGenerator D α b⁻¹ := by rw [hadd, hsum, h3]; group
    _ = rootGenerator D (D.opposite α) (a : F)⁻¹ * (weylWord D α a * weylWord D α (-v)) *
          (rootGenerator D α (-((((-v : Fˣ) : F)) ^ 2) * (a : F)⁻¹) *
            rootGenerator D α b⁻¹) := by rw [h4 (-v)]; simp only [mul_assoc]
    _ = _ := by rw [h6, hadd, hlast, hinv]

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup

namespace Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup

variable {F ι : Type*} [Field F] (D : SteinbergPresentationData ι)

/-- **The rank-one exchange in the full Steinberg group.** For `b ≠ 0` and `w = 1 + bc ≠ 0`,
`x_α(c) x_{-α}(b) = x_{-α}(b / w) · h_α(w / b) h_α(1 / b)⁻¹ · x_α(c / w)`. -/
theorem rootGenerator_mul_opposite (α : ι) {b c : F} (hb : b ≠ 0) (hw : 1 + b * c ≠ 0) :
    rootGenerator D α c * rootGenerator D (D.opposite α) b =
      rootGenerator D (D.opposite α) (b / (1 + b * c)) *
        (torusWord D α (Units.mk0 ((1 + b * c) / b) (div_ne_zero hw hb)) *
          (torusWord D α (Units.mk0 b⁻¹ (inv_ne_zero hb)))⁻¹) *
        rootGenerator D α (c / (1 + b * c)) := by
  have h := congrArg (ofSteinberg D .one)
    (SteinbergGroup.rootGenerator_mul_opposite (D.withRank .one) rfl α hb hw)
  simpa only [map_mul, map_inv, ofSteinberg_rootGenerator, ofSteinberg_torusWord,
    SteinbergPresentationData.withRank_opposite] using h

end Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup

/-! ### Weyl conjugation of root points -/

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

private local instance : IsAffineHom M.H.X.hom := M.affine

/-- The map `C'(k) → G(k)` from the points of the Chevalley model of the simply connected cover. -/
def chevalleyPoints : rationalPoints M.H →* rationalPoints G :=
  (derivedMap (p.derivedCoverChoice d π h)).comp
    (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom)

theorem rootPoint_eq (j : q.pinning.rootIndex) (s : k) :
    rootPoint q M j s = chevalleyPoints q M (M.steinbergX j s) := by
  simp only [rootPoint, steinbergPoints_apply, pinnedFullSteinbergProjection_rootGenerator,
    pinnedSteinbergRoot]
  rfl

/-- The Weyl point `n_i = x_i(1) x_{-i}(-1) x_i(1)` of `G(k)` of a simple root `i`: the image of
the Weyl word of the full Steinberg group. -/
abbrev weylPoint (i : q.pinning.base.support) : rationalPoints G :=
  steinbergPoints q M (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1)

theorem weylPoint_eq (i : q.pinning.base.support) :
    weylPoint q M i = chevalleyPoints q M (M.steinbergW i 1) := by
  simp only [weylPoint, FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul,
    ChevalleyData.ChevGroup.steinbergW]
  change rootPoint q M _ _ * rootPoint q M _ _ * rootPoint q M _ _ = _
  simp only [rootPoint_eq, chevalleySteinbergData_opposite, Units.val_one, inv_one]

/-- **Weyl conjugation of root points.** Conjugation by the Weyl point `n_i` of a simple root
carries `x_j(s)` to `x_{s_i j}(± s)`, with a sign independent of `s`. -/
theorem exists_conj_rootPoint (i : q.pinning.base.support) (j : q.pinning.rootIndex) :
    ∃ ε : ℤˣ, ∀ s : k, weylPoint q M i * rootPoint q M j s * (weylPoint q M i)⁻¹ =
      rootPoint q M (q.pinning.rootDatum.reflectionPerm i j) (((ε : ℤ) : k) * s) := by
  obtain ⟨ε, hε⟩ := exists_map_steinbergW_conj q.pinning M i j
  refine ⟨ε, fun s => ?_⟩
  let toBase : rationalPoints C →* rationalPoints G := derivedMap (p.derivedCoverChoice d π h)
  have e := congrArg toBase (hε s)
  rw [map_mul toBase, map_mul toBase, map_inv toBase] at e
  simpa only [weylPoint_eq, rootPoint_eq, chevalleyPoints, MonoidHom.comp_apply,
    pinnedSteinbergRoot, toBase] using! e

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover

/-! ### Identities in the `n`-fold cover -/

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hζ in
/-- A primitive `n`-th root of unity in `F` forces `n` to be invertible in `F`. -/
theorem natCast_ne_zero : (n : F) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).neZero'.out

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- The group of `n`-th roots of unity has exponent dividing `n`. -/
theorem rootsOfUnity_pow_eq_one (a : rootsOfUnity n F) : a ^ n = 1 :=
  Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity n (a : Fˣ)).mp a.2

/-- Two elements of the cover over the same point of `G(F)` have the same `n`-th power: they
differ by a central `n`-th root of unity. -/
theorem pow_eq_pow_of_rightHom_eq {x y : Cover hζ S}
    (hxy : (extension hζ S).rightHom x = (extension hζ S).rightHom y) : x ^ n = y ^ n := by
  obtain ⟨a, ha⟩ : x * y⁻¹ ∈ (extension hζ S).inl.range := by
    rw [(extension hζ S).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hxy,
      mul_inv_cancel]
  have hx : x = (extension hζ S).inl a * y := by rw [ha, inv_mul_cancel_right]
  have hc : Commute ((extension hζ S).inl a) y :=
    (Subgroup.mem_center_iff.mp (central hζ S ⟨a, rfl⟩) y).symm
  rw [hx, hc.mul_pow, ← map_pow, rootsOfUnity_pow_eq_one, map_one, one_mul]

/-- **Additive lifts are unique.** Two additive maps `F → Cover hζ S` with the same projection to
`G(F)` are equal: every `t ∈ F` is `n • (t / n)`, and lifts of the same point have the same
`n`-th power. -/
theorem eq_of_additive {f g : F → Cover hζ S} (hf : ∀ s t, f (s + t) = f s * f t)
    (hg : ∀ s t, g (s + t) = g s * g t)
    (hfg : ∀ s, (extension hζ S).rightHom (f s) = (extension hζ S).rightHom (g s)) : f = g := by
  have hpow : ∀ f : F → Cover hζ S, (∀ s t, f (s + t) = f s * f t) →
      ∀ (m : ℕ) (s : F), f (m • s) = f s ^ m := by
    intro f hf m s
    have h0 : f 0 = 1 := by
      have e := hf 0 0
      rw [add_zero] at e
      exact mul_eq_left.mp e.symm
    induction m with
    | zero => rw [zero_nsmul, h0, pow_zero]
    | succ m ih => rw [succ_nsmul, hf, ih, pow_succ]
  funext t
  have ht : t = n • (t / n) := by rw [nsmul_eq_mul, mul_div_cancel₀ t (natCast_ne_zero hζ)]
  rw [ht, hpow f hf, hpow g hg, pow_eq_pow_of_rightHom_eq hζ S (hfg _)]

/-- The root lifts are additive. -/
theorem rootLift_add (α : q.pinning.rootIndex) (s t : F) :
    rootLift hζ S α (s + t) = rootLift hζ S α s * rootLift hζ S α t :=
  SplitK2CoverPushout.rootLift_add S _ α s t

/-- The map from the full Steinberg group to the cover. -/
abbrev steinbergLift :
    FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo) →* Cover hζ S :=
  SplitK2CoverPushout.steinbergLift S (hilbertNormResidueSteinbergSymbol hζ)

theorem rightHom_steinbergLift (g : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)) :
    (extension hζ S).rightHom (steinbergLift hζ S g) = steinbergPoints q M g :=
  SplitK2CoverPushout.rightHom_steinbergLift S _ g

/-! #### Weyl conjugation -/

/-- The lift `ñ_i` of the Weyl point of a simple root: the image of the Weyl word `w_i(1)`. -/
abbrev weylLift (i : q.pinning.base.support) : Cover hζ S :=
  steinbergLift hζ S (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1)

theorem rightHom_weylLift (i : q.pinning.base.support) :
    (extension hζ S).rightHom (weylLift hζ S i) = weylPoint q M i :=
  rightHom_steinbergLift hζ S _

/-- **Weyl conjugation of root lifts.** Conjugation by `ñ_i` carries `x̃_j(s)` to
`x̃_{s_i j}(± s)`, with a sign independent of `s`. -/
theorem exists_conj_rootLift (i : q.pinning.base.support) (j : q.pinning.rootIndex) :
    ∃ ε : ℤˣ, ∀ s : F, weylLift hζ S i * rootLift hζ S j s * (weylLift hζ S i)⁻¹ =
      rootLift hζ S (q.pinning.rootDatum.reflectionPerm i j) (((ε : ℤ) : F) * s) := by
  obtain ⟨ε, hε⟩ := exists_conj_rootPoint q M i j
  refine ⟨ε, fun s => ?_⟩
  have e := eq_of_additive hζ S
    (f := fun s => weylLift hζ S i * rootLift hζ S j s * (weylLift hζ S i)⁻¹)
    (g := fun s => rootLift hζ S (q.pinning.rootDatum.reflectionPerm i j) (((ε : ℤ) : F) * s))
    (fun s t => by simp only [rootLift_add]; group)
    (fun s t => by simp only [mul_add, rootLift_add])
    (fun s => by simp only [map_mul, map_inv, rightHom_weylLift, rightHom_rootLift, hε])
  exact congrFun e s

/-! #### The torus -/

/-- The lift `t ↦ (1, t)` of `T(F)` through the distinguished section of the torus cover. -/
abbrev sectionLift (t : rationalPoints p.torus.toGrp) : Cover hζ S :=
  torusLift hζ S (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector t)

theorem rightHom_sectionLift (t : rationalPoints p.torus.toGrp) :
    (extension hζ S).rightHom (sectionLift hζ S t) = torusMap (p.derivedCoverChoice d π h) t := by
  rw [rightHom_torusLift, LocalTorusCover.rightHom_sectionMap]

/-- The distinguished section is multiplicative when the left factor is an `n`-th power. -/
theorem sectionLift_mul_of_mem_left {u : rationalPoints p.torus.toGrp}
    (hu : u ∈ TorusSymbol.powerSubgroup p.torus n) (x : rationalPoints p.torus.toGrp) :
    sectionLift hζ S (u * x) = sectionLift hζ S u * sectionLift hζ S x := by
  rw [sectionLift, sectionLift, sectionLift, ← map_mul]
  congr 1
  simp only [LocalTorusCover.sectionMap_apply]
  rw [TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_left _ _ _ rootsOfUnity_pow_eq_one hu,
    map_one, one_mul]

/-- The distinguished section is multiplicative when the right factor is an `n`-th power. -/
theorem sectionLift_mul_of_mem_right (x : rationalPoints p.torus.toGrp)
    {u : rationalPoints p.torus.toGrp} (hu : u ∈ TorusSymbol.powerSubgroup p.torus n) :
    sectionLift hζ S (x * u) = sectionLift hζ S x * sectionLift hζ S u := by
  rw [sectionLift, sectionLift, sectionLift, ← map_mul]
  congr 1
  simp only [LocalTorusCover.sectionMap_apply]
  rw [TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_right _ _ _ rootsOfUnity_pow_eq_one _ hu,
    map_one, one_mul]

/-- **Torus conjugation of root lifts.** Conjugation by the image of an element of the torus
cover over `t` scales the parameter of a root lift by the value of the root at `t`. -/
theorem torusLift_conj_rootLift (y : LocalTorusCover.Cover hζ p.isSplitTorus δ.bisector)
    (α : q.pinning.rootIndex) (s : F) :
    torusLift hζ S y * rootLift hζ S α s * (torusLift hζ S y)⁻¹ =
      rootLift hζ S α ((p.charEval (SplitCoverSteinbergRootData.ambientRoot q α)
        ((LocalTorusCover.groupExtension hζ p.isSplitTorus δ.bisector).rightHom y) : F) * s) := by
  obtain ⟨e, rfl⟩ := LocalTorusCover.fromK2_surjective hζ p.isSplitTorus δ.bisector y
  have h1 : torusLift hζ S (LocalTorusCover.fromK2 hζ p.isSplitTorus δ.bisector e) =
      SplitK2CoverPushout.fromCover S _ (S.torusHom e) :=
    SplitK2CoverPushout.torusLift_pushoutMap S _ e
  have h2 : ∀ t : F, rootLift hζ S α t = SplitK2CoverPushout.fromCover S _
      (S.steinbergHom (FullSteinbergGroup.rootGenerator _ α t)) := fun _ => rfl
  rw [h1, LocalTorusCover.rightHom_fromK2, h2, h2, ← map_inv, ← map_mul, ← map_mul,
    S.conj_steinbergHom, ambientFullSteinbergTorusAction_rootGenerator]

/-- **Torus words.** The image of the torus word `h_i(a)` of a simple root is
`(c₀, a)ₙ · (1, α_i^∨(a))` for the unit `c₀ = η(α_i^∨)` of the bisector datum. -/
theorem exists_steinbergLift_torusWord (i : q.pinning.base.support) :
    ∃ c : Fˣ, ∀ a : Fˣ,
      steinbergLift hζ S (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) a) =
        (extension hζ S).inl (hilbertNormResidue hζ c a) *
          sectionLift hζ S (TorusSymbol.cocharacterPoint
            (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) a) := by
  refine ⟨δ.eta (Multiplicative.ofAdd (simpleCorootBasis p (q.simpleEquiv i))), fun a => ?_⟩
  have h1 : steinbergLift hζ S (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) a) =
      torusLift hζ S (LocalTorusCover.fromK2 hζ p.isSplitTorus δ.bisector
        (δ.torusCorootLift (q.simpleEquiv i) a)) := by
    change SplitK2CoverPushout.fromCover S _ (S.steinbergHom _) = _
    rw [S.steinbergHom_torusWord]
    exact (SplitK2CoverPushout.torusLift_pushoutMap S _ _).symm
  rw [h1, BisectorDatum.torusCorootLift_eq_inl_mul_sectionMap, map_mul,
    LocalTorusCover.fromK2_inl, LocalTorusCover.fromK2_sectionMap, map_mul,
    MilnorK2.hilbertNormResidue_symbol]
  congr 1
  exact SplitK2CoverPushout.torusLift_inclusion S _ _

/-- **The rank-one exchange in the cover.** For a simple root `α_i` and `b, c ∈ F` such that
`w = 1 + bc = z^n` for a unit `z ∈ Fˣ`,
`x̃_i(c) x̃_{-i}(b) = x̃_{-i}(b / w) · (1, α_i^∨(w)) · x̃_i(c / w)`. -/
theorem rootLift_mul_opposite (i : q.pinning.base.support) {b c : F} (z : Fˣ)
    (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootLift hζ S i c * rootLift hζ S (negIndex q.pinning.rootDatum i) b =
      rootLift hζ S (negIndex q.pinning.rootDatum i) (b / (1 + b * c)) *
        sectionLift hζ S (TorusSymbol.cocharacterPoint
          (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) (z ^ n)) *
        rootLift hζ S i (c / (1 + b * c)) := by
  set y := p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)
  have hT : TorusSymbol.cocharacterPoint y (z ^ n) ∈ TorusSymbol.powerSubgroup p.torus n :=
    TorusSymbol.mem_powerSubgroup.mpr ⟨TorusSymbol.cocharacterPoint y z, (map_pow _ _ _).symm⟩
  by_cases hb : b = 0
  · subst hb
    have h1 : z ^ n = 1 := Units.ext (by rw [← hz, zero_mul, add_zero, Units.val_one])
    simp only [h1, map_one, zero_mul, add_zero, div_one, rootLift_zero, sectionLift,
      LocalTorusCover.sectionMap_one, one_mul, mul_one]
  · have hw : 1 + b * c ≠ 0 := by
      rw [hz]
      exact Units.ne_zero _
    obtain ⟨c0, hc0⟩ := exists_steinbergLift_torusWord hζ S i
    have e := congrArg (steinbergLift hζ S) (FullSteinbergGroup.rootGenerator_mul_opposite
      (chevalleySteinbergData CD .atLeastTwo) (i : q.pinning.rootIndex) hb hw)
    simp only [map_mul, map_inv, hc0] at e
    have hu : Units.mk0 ((1 + b * c) / b) (div_ne_zero hw hb) =
        z ^ n * Units.mk0 b⁻¹ (inv_ne_zero hb) :=
      Units.ext (by rw [Units.val_mk0, Units.val_mul, Units.val_mk0, ← hz, div_eq_mul_inv])
    rw [hu, map_mul (TorusSymbol.cocharacterPoint y), sectionLift_mul_of_mem_left hζ S hT,
      hilbertNormResidue_mul_right, hilbertNormResidue_pow_right_self, one_mul] at e
    have hc : ∀ (a : rootsOfUnity n F) (X Y : Cover hζ S),
        (extension hζ S).inl a * (X * Y) * ((extension hζ S).inl a * Y)⁻¹ = X := by
      intro a X Y
      have hcomm : Commute ((extension hζ S).inl a) X :=
        (Subgroup.mem_center_iff.mp (central hζ S ⟨a, rfl⟩) X).symm
      calc _ = (extension hζ S).inl a * X * ((extension hζ S).inl a)⁻¹ := by group
        _ = X := by rw [hcomm.eq, mul_inv_cancel_right]
    rw [hc] at e
    exact e

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
