import Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverUniqueness
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverAlgebra

/-! # Algebraic identities in the push-out along a symbol of bounded exponent

Identities in the push-out `Cover sym S` of `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`
along a symbol `sym : ExponentSymbol F A n`, used for the big-cell section in
`SymbolSplitCoverSigma` and `SymbolSplitCoverLocal`. `x̃_α(t)` is the root lift `rootLift sym S α t`.

* `pow_eq_pow_of_rightHom_eq`, `eq_of_additive`: two elements over the same point of `G(F)` have
  the same `n`-th power, and two additive maps `F → Cover sym S` over the same map to `G(F)` are
  equal (`t = n • (t / n)`).
* `steinbergLift`, `weylLift`, `exists_conj_rootLift`: the map from the full Steinberg group, the
  lift `ñ_i` of a simple Weyl point, and `ñ_i x̃_j(s) ñ_i⁻¹ = x̃_{s_i j}(± s)`.
* `sectionLift`, `sectionLift_mul_of_mem_left`, `sectionLift_mul_of_mem_right`: the distinguished
  section of the torus cover, multiplicative when one factor is an `n`-th power.
* `torusLift_conj_rootLift`: conjugation by the image of an element of the torus cover over `t`
  carries `x̃_α(s)` to `x̃_α(α(t) s)`.
* `exists_steinbergLift_torusWord`: the image of the torus word `h_i(a)` is
  `s(c, a) · (1, α_i^∨(a))` for a unit `c` depending only on `i`.
* `rootLift_mul_opposite`: the rank-one exchange
  `x̃_i(c) x̃_{-i}(b) = x̃_{-i}(b / w) · (1, α_i^∨(w)) · x̃_i(c / w)` for `w = 1 + bc` an `n`-th
  power.

The Steinberg-group and Chevalley-group identities these rest on
(`FullSteinbergGroup.rootGenerator_mul_opposite`, `SplitK2Cover.exists_conj_rootPoint`) are in `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverAlgebra`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory

/-! ### Identities in the push-out -/

namespace Langlands.Covering.BrylinskiDeligne.SymbolSplitCover

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly LocalSplitCover
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- Two elements of the cover over the same point of `G(F)` have the same `n`-th power: they
differ by a central element of `A`, whose `n`-th power is `1`. -/
theorem pow_eq_pow_of_rightHom_eq {x y : Cover sym S}
    (hxy : (extension sym S).rightHom x = (extension sym S).rightHom y) : x ^ n = y ^ n := by
  obtain ⟨a, ha⟩ : x * y⁻¹ ∈ (extension sym S).inl.range := by
    rw [(extension sym S).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hxy,
      mul_inv_cancel]
  have hx : x = (extension sym S).inl a * y := by rw [ha, inv_mul_cancel_right]
  have hc : Commute ((extension sym S).inl a) y :=
    (Subgroup.mem_center_iff.mp (central sym S ⟨a, rfl⟩) y).symm
  rw [hx, hc.mul_pow, ← map_pow, sym.pow_eq_one, map_one, one_mul]

/-- **Additive lifts are unique.** Two additive maps `F → Cover sym S` with the same projection to
`G(F)` are equal: every `t ∈ F` is `n • (t / n)`, and lifts of the same point have the same
`n`-th power. -/
theorem eq_of_additive {f g : F → Cover sym S} (hf : ∀ s t, f (s + t) = f s * f t)
    (hg : ∀ s t, g (s + t) = g s * g t)
    (hfg : ∀ s, (extension sym S).rightHom (f s) = (extension sym S).rightHom (g s)) : f = g := by
  have hpow : ∀ f : F → Cover sym S, (∀ s t, f (s + t) = f s * f t) →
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
  have ht : t = n • (t / n) := by rw [nsmul_eq_mul, mul_div_cancel₀ t sym.natCast_ne_zero]
  rw [ht, hpow f hf, hpow g hg, pow_eq_pow_of_rightHom_eq sym S (hfg _)]

/-- The root lifts are additive. -/
theorem rootLift_add (α : q.pinning.rootIndex) (s t : F) :
    rootLift sym S α (s + t) = rootLift sym S α s * rootLift sym S α t :=
  SplitK2CoverPushout.rootLift_add S _ α s t

/-- The map from the full Steinberg group to the cover. -/
abbrev steinbergLift :
    FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo) →* Cover sym S :=
  SplitK2CoverPushout.steinbergLift S (sym.symbol)

/-- The map from the full Steinberg group lies over the map to `G(F)`. -/
theorem rightHom_steinbergLift (g : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)) :
    (extension sym S).rightHom (steinbergLift sym S g) = steinbergPoints q M g :=
  SplitK2CoverPushout.rightHom_steinbergLift S _ g

/-! #### Weyl conjugation -/

/-- The lift `ñ_i` of the Weyl point of a simple root: the image of the Weyl word `w_i(1)`. -/
abbrev weylLift (i : q.pinning.base.support) : Cover sym S :=
  steinbergLift sym S (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1)

/-- The lift `ñ_i` lies over the Weyl point. -/
theorem rightHom_weylLift (i : q.pinning.base.support) :
    (extension sym S).rightHom (weylLift sym S i) = weylPoint q M i :=
  rightHom_steinbergLift sym S _

/-- **Weyl conjugation of root lifts.** Conjugation by `ñ_i` carries `x̃_j(s)` to
`x̃_{s_i j}(± s)`, with a sign independent of `s`. -/
theorem exists_conj_rootLift (i : q.pinning.base.support) (j : q.pinning.rootIndex) :
    ∃ ε : ℤˣ, ∀ s : F, weylLift sym S i * rootLift sym S j s * (weylLift sym S i)⁻¹ =
      rootLift sym S (q.pinning.rootDatum.reflectionPerm i j) (((ε : ℤ) : F) * s) := by
  obtain ⟨ε, hε⟩ := exists_conj_rootPoint q M i j
  refine ⟨ε, fun s => ?_⟩
  have e := eq_of_additive sym S
    (f := fun s => weylLift sym S i * rootLift sym S j s * (weylLift sym S i)⁻¹)
    (g := fun s => rootLift sym S (q.pinning.rootDatum.reflectionPerm i j) (((ε : ℤ) : F) * s))
    (fun s t => by simp only [rootLift_add]; group)
    (fun s t => by simp only [mul_add, rootLift_add])
    (fun s => by simp only [map_mul, map_inv, rightHom_weylLift, rightHom_rootLift, hε])
  exact congrFun e s

/-! #### The torus -/

/-- The lift `t ↦ (1, t)` of `T(F)` through the distinguished section of the torus cover. -/
abbrev sectionLift (t : rationalPoints p.torus.toGrp) : Cover sym S :=
  torusLift sym S (SymbolTorusCover.sectionMap sym p.isSplitTorus δ.bisector t)

/-- The distinguished section lies over the map `T(F) → G(F)`. -/
theorem rightHom_sectionLift (t : rationalPoints p.torus.toGrp) :
    (extension sym S).rightHom (sectionLift sym S t) = torusMap (p.derivedCoverChoice d π h) t := by
  rw [rightHom_torusLift, SymbolTorusCover.rightHom_sectionMap]

/-- The distinguished section is multiplicative when the left factor is an `n`-th power. -/
theorem sectionLift_mul_of_mem_left {u : rationalPoints p.torus.toGrp}
    (hu : u ∈ TorusSymbol.powerSubgroup p.torus n) (x : rationalPoints p.torus.toGrp) :
    sectionLift sym S (u * x) = sectionLift sym S u * sectionLift sym S x := by
  rw [sectionLift, sectionLift, sectionLift, ← map_mul]
  congr 1
  simp only [SymbolTorusCover.sectionMap_apply]
  rw [TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_left _ _ _ sym.pow_eq_one hu,
    map_one, one_mul]

/-- The distinguished section is multiplicative when the right factor is an `n`-th power. -/
theorem sectionLift_mul_of_mem_right (x : rationalPoints p.torus.toGrp)
    {u : rationalPoints p.torus.toGrp} (hu : u ∈ TorusSymbol.powerSubgroup p.torus n) :
    sectionLift sym S (x * u) = sectionLift sym S x * sectionLift sym S u := by
  rw [sectionLift, sectionLift, sectionLift, ← map_mul]
  congr 1
  simp only [SymbolTorusCover.sectionMap_apply]
  rw [TorusSymbol.sectionMap_mul,
    TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_right _ _ _ sym.pow_eq_one _ hu,
    map_one, one_mul]

/-- **Torus conjugation of root lifts.** Conjugation by the image of an element of the torus
cover over `t` scales the parameter of a root lift by the value of the root at `t`. -/
theorem torusLift_conj_rootLift (y : SymbolTorusCover.Cover sym p.isSplitTorus δ.bisector)
    (α : q.pinning.rootIndex) (s : F) :
    torusLift sym S y * rootLift sym S α s * (torusLift sym S y)⁻¹ =
      rootLift sym S α ((p.charEval (SplitCoverSteinbergRootData.ambientRoot q α)
        ((SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom y) : F) * s) := by
  obtain ⟨a, ha⟩ := SymbolTorusCover.eq_inl_mul_sectionMap sym p.isSplitTorus δ.bisector y
  set e := TorusK2Cover.sectionMap p.isSplitTorus δ.bisector
    ((SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom y) with he
  have hy : y = (SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).inl a *
      SymbolTorusCover.fromK2 sym p.isSplitTorus δ.bisector e := by
    rw [he, SymbolTorusCover.fromK2_sectionMap]
    exact ha
  have hr : (SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom y =
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e := by
    conv_lhs => rw [hy]
    rw [map_mul, GroupExtension.rightHom_inl, one_mul, SymbolTorusCover.rightHom_fromK2]
  have hc : ∀ Z : Cover sym S,
      (extension sym S).inl a * Z * ((extension sym S).inl a)⁻¹ = Z := fun Z => by
    rw [← (Subgroup.mem_center_iff.mp (central sym S ⟨a, rfl⟩) Z), mul_inv_cancel_right]
  have h0 : torusLift sym S y = (extension sym S).inl a *
      SplitK2CoverPushout.fromCover S _ (S.torusHom e) := by
    rw [hy, map_mul]
    exact congrArg₂ (· * ·) (SplitK2CoverPushout.torusLift_inclusion S _ a)
      (SplitK2CoverPushout.torusLift_pushoutMap S _ e)
  have h2 : ∀ t : F, rootLift sym S α t = SplitK2CoverPushout.fromCover S _
      (S.steinbergHom (FullSteinbergGroup.rootGenerator _ α t)) := fun _ => rfl
  have h3 : ∀ X Y : Cover sym S, (extension sym S).inl a * X * Y *
      ((extension sym S).inl a * X)⁻¹ = X * Y * X⁻¹ := fun X Y => by
    rw [← hc (X * Y * X⁻¹)]
    group
  rw [h0, hr, h3, h2, h2, ← map_inv, ← map_mul, ← map_mul, S.conj_steinbergHom,
    ambientFullSteinbergTorusAction_rootGenerator]

/-- **Torus words.** The image of the torus word `h_i(a)` of a simple root is
`s(c, a) · (1, α_i^∨(a))`, where `s` is the symbol, for a unit `c` depending only on `i`. -/
theorem exists_steinbergLift_torusWord (i : q.pinning.base.support) :
    ∃ c : Fˣ, ∀ a : Fˣ,
      steinbergLift sym S (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) a) =
        (extension sym S).inl (sym.symbol c a) *
          sectionLift sym S (TorusSymbol.cocharacterPoint
            (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) a) := by
  refine ⟨δ.eta (Multiplicative.ofAdd (simpleCorootBasis p (q.simpleEquiv i))), fun a => ?_⟩
  have h1 : steinbergLift sym S (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) a) =
      torusLift sym S (SymbolTorusCover.fromK2 sym p.isSplitTorus δ.bisector
        (δ.torusCorootLift (q.simpleEquiv i) a)) := by
    change SplitK2CoverPushout.fromCover S _ (S.steinbergHom _) = _
    rw [S.steinbergHom_torusWord]
    exact (SplitK2CoverPushout.torusLift_pushoutMap S _ _).symm
  rw [h1, BisectorDatum.torusCorootLift_eq_inl_mul_sectionMap, map_mul,
    SymbolTorusCover.fromK2_inl, SymbolTorusCover.fromK2_sectionMap, map_mul,
    MilnorK2.lift_symbol]
  congr 1
  exact SplitK2CoverPushout.torusLift_inclusion S _ _

/-- **The rank-one exchange in the cover.** For a simple root `α_i` and `b, c ∈ F` such that
`w = 1 + bc` is an `n`-th power `z^n`,
`x̃_i(c) x̃_{-i}(b) = x̃_{-i}(b / w) · (1, α_i^∨(w)) · x̃_i(c / w)`. -/
theorem rootLift_mul_opposite (i : q.pinning.base.support) {b c : F} (z : Fˣ)
    (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootLift sym S i c * rootLift sym S (negIndex q.pinning.rootDatum i) b =
      rootLift sym S (negIndex q.pinning.rootDatum i) (b / (1 + b * c)) *
        sectionLift sym S (TorusSymbol.cocharacterPoint
          (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) (z ^ n)) *
        rootLift sym S i (c / (1 + b * c)) := by
  set y := p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)
  have hT : TorusSymbol.cocharacterPoint y (z ^ n) ∈ TorusSymbol.powerSubgroup p.torus n :=
    TorusSymbol.mem_powerSubgroup.mpr ⟨TorusSymbol.cocharacterPoint y z, (map_pow _ _ _).symm⟩
  by_cases hb : b = 0
  · subst hb
    have h1 : z ^ n = 1 := Units.ext (by rw [← hz, zero_mul, add_zero, Units.val_one])
    simp only [h1, map_one, zero_mul, add_zero, div_one, rootLift_zero, sectionLift,
      SymbolTorusCover.sectionMap_one, one_mul, mul_one]
  · have hw : 1 + b * c ≠ 0 := by
      rw [hz]
      exact Units.ne_zero _
    obtain ⟨c0, hc0⟩ := exists_steinbergLift_torusWord sym S i
    have e := congrArg (steinbergLift sym S) (FullSteinbergGroup.rootGenerator_mul_opposite
      (chevalleySteinbergData CD .atLeastTwo) (i : q.pinning.rootIndex) hb hw)
    simp only [map_mul, map_inv, hc0] at e
    have hu : Units.mk0 ((1 + b * c) / b) (div_ne_zero hw hb) =
        z ^ n * Units.mk0 b⁻¹ (inv_ne_zero hb) :=
      Units.ext (by rw [Units.val_mk0, Units.val_mul, Units.val_mk0, ← hz, div_eq_mul_inv])
    rw [hu, map_mul (TorusSymbol.cocharacterPoint y), sectionLift_mul_of_mem_left sym S hT,
      SteinbergSymbol.map_mul_right, sym.symbol_pow_right, one_mul] at e
    have hc : ∀ (a : A) (X Y : Cover sym S),
        (extension sym S).inl a * (X * Y) * ((extension sym S).inl a * Y)⁻¹ = X := by
      intro a X Y
      have hcomm : Commute ((extension sym S).inl a) X :=
        (Subgroup.mem_center_iff.mp (central sym S ⟨a, rfl⟩) X).symm
      calc _ = (extension sym S).inl a * X * ((extension sym S).inl a)⁻¹ := by group
        _ = X := by rw [hcomm.eq, mul_inv_cancel_right]
    rw [hc] at e
    exact e

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
