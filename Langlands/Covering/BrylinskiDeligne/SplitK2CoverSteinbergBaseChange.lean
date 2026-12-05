import Langlands.Covering.BrylinskiDeligne.SplitK2CoverFieldChange
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUnipotentSplitting
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

/-! # Change of field of covers through the full Steinberg group

Let `k → K` be a field extension, `p` a split pinning of `G` over `k` with simply connected
derived cover `C → D → G` and based pinning `q`, `M` a Chevalley model of `q.pinning`, and
`pK`, `qK` base changes of `p` and `q` to `K` with a Chevalley model `MK` of the pinning of
`qK`. Signs `ε_a = ±1` comparing the signed root points `x_a(t)` of `M` and `MK` under scalar
extension (`RootSigns`, the data supplied by `PinnedSteinbergRootBaseChangeStatement`) give the
following.

* `RootSigns.hom`: the homomorphism `St(k) → St(K)` of full Steinberg groups (relations (A),
  (B) and (B′)) with `x_a(t) ↦ x_{a'}(ε_a t)`, defined by `FullSteinbergGroup.evaluate`. The
  relation (B) is carried over by `RootSubgroupInjectiveStatement` over `K`; (B′) by
  `ε_{-a} = ε_a`.
* It lies over scalar extension of points (`steinbergPoints_hom`, `projection_hom`), it
  intertwines the actions of the ambient tori (`hom_ambientAction`) and it sends a torus word
  `h_a(x)` to `h_{a'}(ε_a x) h_{a'}(ε_a)⁻¹` (`hom_torusWord`), hence to `h_{a'}(x)` on simple
  roots (`hom_torusWord_simple`).
* `steinbergHom_hom_ker`: for a cover `SK` over `K` in which the kernel of `St(K) → C(K)`
  goes to its symbol, `SK ∘ hom` is `K₂(k) → K₂(K)` of the symbol on the kernel of
  `St(k) → C(k)`. With the uniqueness of covers, every cover over `K` has that property
  (`SteinbergTorusCover.steinbergHom_ker`).
* `RootSigns.coverHom`: from the cover `steinbergCover` over `k` built from the full Steinberg
  group to any such cover over `K`, through `centralPushoutLift` and
  `SplitCoverAssembly.Data.desc`.
* `fieldChangeExists_of`: `SteinbergTorusCover.FieldChangeExistsStatement`, given as
  hypotheses the statements used: base change of signed root points, injectivity on root
  subgroups, uniqueness of covers in two universe instances, and the presentation,
  universality and kernel-symbol statements for the full pinned Steinberg group.

Sources: R. Steinberg, *Lectures on Chevalley Groups* (AMS 2016), Chapter 3, Lemmas 19 and 20
(pp. 22–23) and Chapter 7, Theorem 10 (p. 49); J.-L. Brylinski and P. Deligne, *Central
extensions of reductive groups by K₂*, Publ. Math. IHÉS 94 (2001), Introduction (p. 6) and
§11.1, (11.1.4)–(11.1.5) (p. 73); W. T. Gan and F. Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §2.4–2.5 (pp. 197–199).
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj commutatorElement

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open SplitCoverSteinbergRootData (ambientRoot)

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### Generic facts -/

/-- In a group, central factors in a product of three terms can be collected in front. -/
theorem mul_mul_inv_of_mem_center {Γ : Type*} [Group Γ] {z₁ z₂ z₃ : Γ}
    (h₂ : z₂ ∈ Subgroup.center Γ) (h₃ : z₃ ∈ Subgroup.center Γ) (A B C : Γ) :
    z₁ * A * (z₂ * B) * (z₃ * C)⁻¹ = z₁ * z₂ * z₃⁻¹ * (A * B * C⁻¹) := by
  have e₂ : A * z₂ = z₂ * A := Subgroup.mem_center_iff.1 h₂ A
  have e₃ : A * B * C⁻¹ * z₃⁻¹ = z₃⁻¹ * (A * B * C⁻¹) :=
    Subgroup.mem_center_iff.1 (inv_mem h₃) _
  calc z₁ * A * (z₂ * B) * (z₃ * C)⁻¹ = z₁ * (A * z₂) * B * C⁻¹ * z₃⁻¹ := by group
    _ = z₁ * z₂ * (A * B * C⁻¹ * z₃⁻¹) := by rw [e₂]; group
    _ = z₁ * z₂ * z₃⁻¹ * (A * B * C⁻¹) := by rw [e₃]; group

/-- **Twisted torus defects.** Let `H : Fˣ → Γ` satisfy `H(u) H(v) = c(u, v) H(uv)` with central
values `c(u, v)`, and let `c(e, ·)` be multiplicative. Then `H'(x) = H(ex) H(e)⁻¹` satisfies
`H'(x) H'(y) H'(xy)⁻¹ = c(x, y)`. -/
theorem twisted_defect {F : Type*} [Field F] {Γ A : Type*} [Group Γ] [CommGroup A]
    (j : A →* Γ) (hj : ∀ a, j a ∈ Subgroup.center Γ) (H : Fˣ → Γ) (c : Fˣ → Fˣ → A)
    (hH : ∀ u v, H u * H v = j (c u v) * H (u * v)) (e x y : Fˣ)
    (hce : c e (x * y) = c e x * c e y) :
    H (e * x) * (H e)⁻¹ * (H (e * y) * (H e)⁻¹) * (H (e * (x * y)) * (H e)⁻¹)⁻¹ =
      j (c x y) := by
  have key : ∀ w, H (e * w) * (H e)⁻¹ = (j (c e w))⁻¹ * (H e * H w * (H e)⁻¹) := by
    intro w
    rw [hH e w]
    group
  have hxy : H x * H y * (H (x * y))⁻¹ = j (c x y) := by
    rw [hH x y]
    group
  have hA : H e * H x * (H e)⁻¹ * (H e * H y * (H e)⁻¹) * (H e * H (x * y) * (H e)⁻¹)⁻¹ =
      j (c x y) := by
    calc _ = H e * (H x * H y * (H (x * y))⁻¹) * (H e)⁻¹ := by group
      _ = _ := by rw [hxy, Subgroup.mem_center_iff.1 (hj _) (H e), mul_inv_cancel_right]
  rw [key x, key y, key (x * y),
    mul_mul_inv_of_mem_center (inv_mem (hj _)) (inv_mem (hj _)), hA, inv_inv, hce,
    ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [mul_comm (c e x) (c e y)]
  group

section Kernel

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}

/-- Two homomorphisms out of the kernel of `St → C(k)` agree when they agree on the torus
defects, which generate the kernel. -/
theorem _root_.Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData.FullKernelData.ker_hom_ext (KD : FullKernelData q M Q) {Γ : Type*} [Group Γ]
    {f g : (pinnedFullSteinbergProjection q.pinning M).ker →* Γ}
    (hfg : ∀ α a b, f ⟨_, torusDefect_mem_ker q M α a b⟩ = g ⟨_, torusDefect_mem_ker q M α a b⟩) :
    f = g := by
  set Sd := ⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
    {FullSteinbergGroup.torusDefect (chevalleySteinbergData CD .atLeastTwo) α a b}
  have hKd : Subgroup.closure Sd ≤ (pinnedFullSteinbergProjection q.pinning M).ker := by
    rw [Subgroup.closure_le]
    simp only [Sd, Set.iUnion_subset_iff, Set.singleton_subset_iff]
    exact fun α a b => torusDefect_mem_ker q M α a b
  have key : ∀ x (hx : x ∈ Subgroup.closure Sd), f ⟨x, hKd hx⟩ = g ⟨x, hKd hx⟩ := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have hx' := hx
      simp only [Sd, Set.mem_iUnion, Set.mem_singleton_iff] at hx'
      obtain ⟨α, a, b, rfl⟩ := hx'
      exact hfg α a b
    | one =>
      change f 1 = g 1
      rw [map_one, map_one]
    | mul x y hx hy ihx ihy =>
      change f (⟨x, hKd hx⟩ * ⟨y, hKd hy⟩) = g (⟨x, hKd hx⟩ * ⟨y, hKd hy⟩)
      rw [map_mul, map_mul, ihx, ihy]
    | inv x hx ihx =>
      change f (⟨x, hKd hx⟩⁻¹) = g (⟨x, hKd hx⟩⁻¹)
      rw [map_inv, map_inv, ihx]
  ext ⟨z, hz⟩
  exact key z (KD.ker_le_closure hz)

variable (δ : BisectorDatum p Q)

/-- In the cover built from the full Steinberg group, an element of the kernel of `St → C(k)`
goes to the image of its symbol. -/
theorem steinbergCover_steinbergHom_ker (KD : FullKernelData q M Q)
    (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (z : (pinnedFullSteinbergProjection q.pinning M).ker) :
    (steinbergCover δ KD hR).steinbergHom z =
      (steinbergCover δ KD hR).extension.inl (KD.symbol z) := by
  change (steinbergData δ KD hR).rootFactor (KD.fromSteinberg z) = _
  rw [KD.fromSteinberg_ker]
  exact congrArg Prod.fst (congrArg Subtype.val
    (congrFun (SplitCoverCorootComparison.rootPullbackEquiv (KD.rootData hR) δ).inl_comm
      (KD.symbol z)))

/-- Given uniqueness of covers, every cover sends an element of the kernel of `St → C(k)` to the
image of its symbol. -/
theorem SteinbergTorusCover.steinbergHom_ker
    (hU : SteinbergTorusCoverUniqueStatement.{u, u, w}) (KD : FullKernelData q M Q)
    (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) {E : Type w} [Group E]
    {δ : BisectorDatum p Q} (S : SteinbergTorusCover q M δ E)
    (z : (pinnedFullSteinbergProjection q.pinning M).ker) :
    S.steinbergHom z = S.extension.inl (KD.symbol z) := by
  obtain ⟨f, hs, ht⟩ := hU q M δ (steinbergCover δ KD hR) S
  rw [← hs, steinbergCover_steinbergHom_ker]
  exact SteinbergTorusCover.apply_inl_of_compat _ _ (f := f.toMonoidHom) ht (KD.symbol z)

end Kernel

/-- A base change of a split pinning preserves the pairings of roots and coroots. -/
theorem pairing_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    (pK : p.BaseChange K) (i j : pK.pinning.rootIndex) :
    pK.pinning.rootDatum.pairing i j = p.rootDatum.pairing (pK.indexEquiv i) (pK.indexEquiv j) := by
  change pK.pinning.rootDatum.root' i (pK.pinning.rootDatum.coroot j) =
    p.rootDatum.root' (pK.indexEquiv i) (p.rootDatum.coroot (pK.indexEquiv j))
  rw [← SplitPinning.BaseChange.cocharacterEquiv_coroot, SplitPinning.BaseChange.root'_cocharacterEquiv]

/-- Evaluation of characters commutes with scalar extension of torus points: `χ_K(t_K)` is the
image of `χ(t)` in `Kˣ`. -/
theorem charEval_torusPointMap {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
    (pK : p.BaseChange K) (χ : characterLattice p.torus) (t : rationalPoints p.torus.toGrp) :
    pK.pinning.charEval (pK.characterEquiv χ) (pK.torusPointMap t) =
      Units.map (algebraMap k K).toMonoidHom (p.charEval χ t) := by
  have e : (pK.pinning.charEval (pK.characterEquiv χ)).comp pK.torusPointMap =
      (Units.map (algebraMap k K).toMonoidHom).comp (p.charEval χ) :=
    MonoidHom.eq_of_eqOn_dense (TorusSymbol.closure_cocharacterPoint_eq_top p.isSplitTorus) (by
      rintro _ ⟨y, a, rfl⟩
      simp only [MonoidHom.comp_apply]
      rw [SplitPinning.BaseChange.torusPointMap_cocharacterPoint]
      erw [SplitPinning.charEval_torusCocharacterPoint, SplitPinning.charEval_torusCocharacterPoint]
      rw [SplitPinning.BaseChange.latticePairing_equiv, map_zpow])
  exact DFunLike.congr_fun e t

namespace SteinbergBaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k) {pK : p.BaseChange K} (qK : q.BaseChange K pK)
  {CDK : ChevalleyLieData qK.toDerivedCoverPinning.pinning.rootDatum
    qK.toDerivedCoverPinning.pinning.base}
  (MK : CDK.toChevalleyData.ChevGroup K)

/-- Signs comparing the signed root points of the two Chevalley models under scalar extension,
as provided by `PinnedSteinbergRootBaseChangeStatement` for the cover. -/
structure RootSigns where
  sign : qK.coverPinning.pinning.rootIndex → ℤˣ
  sign_simple : ∀ a ∈ qK.coverPinning.pinning.base.support, sign a = 1
  sign_reflectionPerm :
    ∀ a, sign (qK.coverPinning.pinning.rootDatum.reflectionPerm a a) = sign a
  rationalExtend_root : ∀ (a : qK.coverPinning.pinning.rootIndex) (t : k),
    rationalExtend k K C (pinnedSteinbergRoot q.pinning M (qK.coverPinning.indexEquiv a) t) =
      pinnedSteinbergRoot qK.coverPinning.pinning MK a (((sign a : ℤ) : K) * algebraMap k K t)

theorem nonempty_rootSigns (hA : PinnedSteinbergRootBaseChangeStatement.{u}) :
    Nonempty (RootSigns M qK MK) := by
  obtain ⟨ε, h1, h2, h3⟩ := hA k K C q.pinning CD M qK.coverPinning CDK MK
  exact ⟨⟨ε, h1, h2, h3⟩⟩

variable {M qK MK}

/-- The root index over `K` matched with a root index over `k`. -/
abbrev idx (a : q.pinning.rootIndex) : qK.toDerivedCoverPinning.pinning.rootIndex :=
  qK.coverPinning.indexEquiv.symm a

private theorem indexEquiv_symm_negIndex (a : q.pinning.rootIndex) :
    qK.coverPinning.indexEquiv.symm (negIndex q.pinning.rootDatum a) =
      negIndex qK.coverPinning.pinning.rootDatum (qK.coverPinning.indexEquiv.symm a) := by
  apply qK.coverPinning.pinning.rootDatum.root.injective
  rw [negIndex_apply, negIndex_apply, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, ← qK.coverPinning.characterEquiv_root,
    ← qK.coverPinning.characterEquiv_root, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  exact qK.coverPinning.characterEquiv.toLinearMap.map_neg _

/-- Matched root indices of opposite roots are opposite. -/
theorem idx_negIndex (a : q.pinning.rootIndex) :
    idx (qK := qK) (negIndex q.pinning.rootDatum a) =
      negIndex qK.toDerivedCoverPinning.pinning.rootDatum (idx (qK := qK) a) :=
  indexEquiv_symm_negIndex a

/-- The matched root of `G_K` at a matched root index is the identified matched root of `G`. -/
theorem ambientRoot_idx (a : q.pinning.rootIndex) :
    ambientRoot qK.toDerivedCoverPinning (idx (qK := qK) a) =
      pK.characterEquiv (ambientRoot q a) := by
  change pK.pinning.rootDatum.root (pK.indexEquiv.symm (q.indexEquiv
    (qK.coverPinning.indexEquiv (qK.coverPinning.indexEquiv.symm a)))) =
      pK.characterEquiv (p.rootDatum.root (q.indexEquiv a))
  rw [Equiv.apply_symm_apply]
  conv_rhs => rw [← pK.indexEquiv.apply_symm_apply (q.indexEquiv a),
    SplitPinning.BaseChange.characterEquiv_root]

/-- Steinberg's condition on `k` implies Steinberg's condition on `K` for the base-changed
cover. -/
theorem steinbergFieldCondition_baseChange (hk : SteinbergFieldCondition q) :
    SteinbergFieldCondition qK.toDerivedCoverPinning := by
  by_cases hKi : Infinite K
  · exact Or.inl hKi
  have hKf : Finite K := not_infinite_iff_finite.1 hKi
  have hkf : Finite k := Finite.of_injective _ (algebraMap k K).injective
  rcases hk with hki | ⟨h4, h9⟩
  · exact absurd hki (not_infinite_iff_finite.2 hkf)
  have hle : Nat.card k ≤ Nat.card K :=
    Nat.card_le_card_of_injective _ (algebraMap k K).injective
  refine Or.inr ⟨lt_of_lt_of_le h4 hle, ?_⟩
  by_cases hK9 : Nat.card K = 9
  · right
    have hk9 : Nat.card k = 9 := by
      let := Fintype.ofFinite k
      let := Fintype.ofFinite K
      obtain ⟨n, hn⟩ : ∃ n, Nat.card K = Nat.card k ^ n := by
        refine ⟨Module.finrank k K, ?_⟩
        simp only [Nat.card_eq_fintype_card]
        exact Module.card_eq_pow_finrank
      rcases n with _ | _ | n
      · rw [pow_zero] at hn
        omega
      · rw [pow_one] at hn
        omega
      · have h2 : Nat.card k ^ 2 ≤ Nat.card k ^ (n + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    rcases h9 with h9 | hroots
    · exact absurd hk9 h9
    intro a ha
    obtain ⟨b, hb, hba, hab⟩ :=
      hroots (qK.coverPinning.indexEquiv a) ((qK.coverPinning.simple_iff a).1 ha)
    refine ⟨qK.coverPinning.indexEquiv.symm b, ?_, ?_, ?_⟩
    · exact (qK.coverPinning.simple_iff _).2 (by rw [Equiv.apply_symm_apply]; exact hb)
    · intro e
      apply hba
      rw [← e, Equiv.apply_symm_apply]
    · change qK.coverPinning.pinning.rootDatum.pairing a _ ≠ 0
      rwa [pairing_baseChange, Equiv.apply_symm_apply]
  · exact Or.inl hK9

namespace RootSigns

variable (ε : RootSigns M qK MK)

/-- The family of root generators `x_{a'}(ε_a t)` of the full Steinberg group over `K`. -/
def family (a : q.pinning.rootIndex) (t : k) :
    FullSteinbergGroup K (chevalleySteinbergData CDK .atLeastTwo) :=
  FullSteinbergGroup.rootGenerator _ (idx (qK := qK) a)
    (((ε.sign (qK.coverPinning.indexEquiv.symm a) : ℤ) : K) * algebraMap k K t)

/-- The image of a sign in `K`. -/
abbrev signK (a : q.pinning.rootIndex) : K := ((ε.sign (idx (qK := qK) a) : ℤ) : K)

theorem signK_mul_self (a : q.pinning.rootIndex) : ε.signK a * ε.signK a = 1 := by
  rcases Int.units_eq_one_or (ε.sign (idx (qK := qK) a)) with h | h <;> simp [signK, h]

theorem family_apply (a : q.pinning.rootIndex) (t : k) :
    ε.family a t = FullSteinbergGroup.rootGenerator _ (idx (qK := qK) a)
      (ε.signK a * algebraMap k K t) :=
  rfl

theorem signK_negIndex (a : q.pinning.rootIndex) :
    ε.signK (negIndex q.pinning.rootDatum a) = ε.signK a := by
  have e := ε.sign_reflectionPerm (qK.coverPinning.indexEquiv.symm a)
  simp only [signK, idx, indexEquiv_symm_negIndex a]
  rw [negIndex_apply, e]

/-- The family `x_{a'}(ε_a t)` lies over the scalar extension of `x_a(t)`. -/
theorem steinbergPoints_family (a : q.pinning.rootIndex) (t : k) :
    steinbergPoints qK.toDerivedCoverPinning MK (ε.family a t) =
      rationalExtend k K G (steinbergPoints q M (FullSteinbergGroup.rootGenerator _ a t)) := by
  rw [steinbergPoints_apply, steinbergPoints_apply, family,
    pinnedFullSteinbergProjection_rootGenerator, pinnedFullSteinbergProjection_rootGenerator]
  change rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map π ≫
      (GroupScheme.baseChange (baseMap k K)).map d) _ =
    rationalExtend k K G (rationalPoints.map (π ≫ d) _)
  rw [SplitPinning.rationalExtend_derivedMap]
  congr 1
  have e := ε.rationalExtend_root (idx (qK := qK) a) t
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

/-- The sign as a unit of `K`. -/
def signUnit (a : q.pinning.rootIndex) : Kˣ :=
  Units.map (Int.castRingHom K).toMonoidHom (ε.sign (idx (qK := qK) a))

@[simp] theorem coe_signUnit (a : q.pinning.rootIndex) : (ε.signUnit a : K) = ε.signK a :=
  rfl

/-- The unit `ε_a x` of `K` attached to `x ∈ kˣ`. -/
def unitParam (a : q.pinning.rootIndex) (x : kˣ) : Kˣ :=
  ε.signUnit a * Units.map (algebraMap k K).toMonoidHom x

@[simp] theorem coe_unitParam (a : q.pinning.rootIndex) (x : kˣ) :
    (ε.unitParam a x : K) = ε.signK a * algebraMap k K x :=
  rfl

theorem unitParam_neg (a : q.pinning.rootIndex) (x : kˣ) :
    ε.unitParam a (-x) = -ε.unitParam a x := by
  ext
  simp only [coe_unitParam, Units.val_neg, map_neg, mul_neg]

theorem signK_inv (a : q.pinning.rootIndex) : (ε.signK a)⁻¹ = ε.signK a := by
  rw [inv_eq_of_mul_eq_one_right (ε.signK_mul_self a)]

/-- Weyl words of the family are Weyl words of the full Steinberg group over `K`. -/
theorem weylWord_family (a : q.pinning.rootIndex) (x : kˣ) :
    (chevalleySteinbergData CD .atLeastTwo).weylWord ε.family a x =
      (chevalleySteinbergData CDK .atLeastTwo).weylWord
        (FullSteinbergGroup.rootGenerator _) (idx (qK := qK) a) (ε.unitParam a x) := by
  simp only [SteinbergPresentationData.weylWord, chevalleySteinbergData_opposite, family_apply,
    idx_negIndex, signK_negIndex, coe_unitParam]
  congr 3
  rw [map_neg, map_inv₀, mul_neg, neg_inj, mul_inv, signK_inv]

/-- The family satisfies the rank-one Weyl relation (B′). -/
theorem rankOne_family (a : q.pinning.rootIndex) (x : kˣ) (u : k) :
    (chevalleySteinbergData CD .atLeastTwo).weylWord ε.family a x * ε.family a u *
        (chevalleySteinbergData CD .atLeastTwo).weylWord ε.family a (-x) =
      ε.family ((chevalleySteinbergData CD .atLeastTwo).opposite a)
        (-((x : k) ^ (-2 : ℤ)) * u) := by
  have hK := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := K)
    (chevalleySteinbergData CDK .atLeastTwo)).1.2 (idx (qK := qK) a) (ε.unitParam a x)
    (ε.signK a * algebraMap k K u)
  rw [weylWord_family, weylWord_family, unitParam_neg]
  refine hK.trans ?_
  change FullSteinbergGroup.rootGenerator _
      (negIndex qK.toDerivedCoverPinning.pinning.rootDatum (idx (qK := qK) a)) _ =
    FullSteinbergGroup.rootGenerator _ (idx (qK := qK) (negIndex q.pinning.rootDatum a))
      (ε.signK (negIndex q.pinning.rootDatum a) * _)
  rw [idx_negIndex, signK_negIndex]
  congr 1
  have hs := ε.signK_mul_self a
  rw [coe_unitParam, map_mul, map_neg, map_zpow₀, mul_zpow]
  have h2 : ε.signK a ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_two, hs, inv_one]
  rw [h2, one_mul]
  ring

/-- The family lies in the root subgroup over `K` of every set of roots containing the matched
root. -/
theorem family_mem {Ψ : Set qK.toDerivedCoverPinning.pinning.rootIndex}
    {a : q.pinning.rootIndex} (ha : idx (qK := qK) a ∈ Ψ) (t : k) :
    ε.family a t ∈ steinbergRootSubgroup K (chevalleySteinbergData CDK .atLeastTwo) Ψ :=
  rootGenerator_mem_steinbergRootSubgroup _ ha _

/-- A height function of the root datum over `k`, transported to the characters of the torus
of the base-changed cover. -/
def heightK (ht : characterLattice q.pinning.torus →+ ℤ) :
    characterLattice qK.toDerivedCoverPinning.pinning.torus →+ ℤ :=
  ht.comp qK.coverPinning.characterEquiv.symm.toLinearMap.toAddMonoidHom

omit ε in
theorem heightK_root (ht : characterLattice q.pinning.torus →+ ℤ) (a : q.pinning.rootIndex) :
    heightK (qK := qK) ht (qK.toDerivedCoverPinning.pinning.rootDatum.root (idx (qK := qK) a)) =
      ht (q.pinning.rootDatum.root a) := by
  change ht (qK.coverPinning.characterEquiv.symm
    (qK.coverPinning.pinning.rootDatum.root (qK.coverPinning.indexEquiv.symm a))) = _
  rw [qK.coverPinning.characterEquiv_symm_root, Equiv.apply_symm_apply]

/-- The family satisfies the commutator relation (B), by injectivity of `St → C(K) → G(K)` on
the root subgroup of the roots of positive height. -/
theorem commutator_family (hI : RootSubgroupInjectiveStatement.{u})
    (a b : q.pinning.rootIndex) (hab : b ≠ (chevalleySteinbergData CD .atLeastTwo).opposite a)
    (t u : k) :
    ⁅ε.family a t, ε.family b u⁆ =
      (chevalleySteinbergData CD .atLeastTwo).commutatorProduct ε.family a b hab t u := by
  have hopp : q.pinning.rootDatum.root a ≠ -q.pinning.rootDatum.root b :=
    root_ne_neg_root_of_ne_negIndex hab
  set ex := CD.commutatorExpansion a b hopp
  set Ψ : Set qK.toDerivedCoverPinning.pinning.rootIndex :=
    {r | 0 < heightK (qK := qK) ex.height (qK.toDerivedCoverPinning.pinning.rootDatum.root r)}
  have hΨ : IsClosedPositive qK.toDerivedCoverPinning.pinning.rootDatum
      (heightK (qK := qK) ex.height) Ψ :=
    isClosedPositive_setOf_pos _ _
  have hmem : ∀ r, 0 < ex.height (q.pinning.rootDatum.root r) → idx (qK := qK) r ∈ Ψ := by
    intro r hr
    change 0 < heightK (qK := qK) ex.height _
    rw [heightK_root]
    exact hr
  have hterm' : ∀ term ∈ (chevalleySteinbergData CD .atLeastTwo).commutatorTerms a b hab,
      0 < ex.height (q.pinning.rootDatum.root term.root) := by
    intro term hterm
    simp only [chevalleySteinbergData, List.mem_map] at hterm
    obtain ⟨c, -, rfl⟩ := hterm
    change 0 < ex.height (q.pinning.rootDatum.root c.root)
    rw [c.root_eq, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    exact add_pos (mul_pos (by exact_mod_cast c.i_pos) ex.height_pos_left)
      (mul_pos (by exact_mod_cast c.j_pos) ex.height_pos_right)
  have hL : ⁅ε.family a t, ε.family b u⁆ ∈
      steinbergRootSubgroup K (chevalleySteinbergData CDK .atLeastTwo) Ψ := by
    have hx := ε.family_mem (hmem a ex.height_pos_left) t
    have hy := ε.family_mem (hmem b ex.height_pos_right) u
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  have hR : (chevalleySteinbergData CD .atLeastTwo).commutatorProduct ε.family a b hab t u ∈
      steinbergRootSubgroup K (chevalleySteinbergData CDK .atLeastTwo) Ψ := by
    refine list_prod_mem fun g hg => ?_
    obtain ⟨term, hterm, rfl⟩ := List.mem_map.1 hg
    exact ε.family_mem (hmem _ (hterm' term hterm)) _
  refine hI qK.toDerivedCoverPinning MK (heightK (qK := qK) ex.height) Ψ hΨ hL hR ?_
  have hk := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := k)
    (chevalleySteinbergData CD .atLeastTwo)).2.2 a b hab t u
  have e := congrArg ((rationalExtend k K G).comp (steinbergPoints q M)) hk
  rw [map_commutatorElement, SteinbergPresentationData.map_commutatorProduct] at e
  rw [map_commutatorElement, SteinbergPresentationData.map_commutatorProduct]
  simp only [steinbergPoints_family]
  exact e

/-- The family `x_{a'}(ε_a t)` satisfies all of the full Steinberg relations over `k`. -/
theorem satisfiesFull (hI : RootSubgroupInjectiveStatement.{u}) :
    (chevalleySteinbergData CD .atLeastTwo).SatisfiesFullSteinbergRelations ε.family := by
  have hadd : ∀ a s t, ε.family a s * ε.family a t = ε.family a (s + t) := by
    intro a s t
    simp only [family_apply]
    rw [(FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := K)
      (chevalleySteinbergData CDK .atLeastTwo)).1.1, map_add, mul_add]
  exact ⟨⟨hadd, ε.rankOne_family⟩, ⟨hadd, ε.commutator_family hI⟩⟩

/-- The homomorphism `St(k) → St(K)` of full Steinberg groups sending `x_a(t)` to
`x_{a'}(ε_a t)`. -/
def hom (hI : RootSubgroupInjectiveStatement.{u}) :
    FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) →*
      FullSteinbergGroup K (chevalleySteinbergData CDK .atLeastTwo) :=
  FullSteinbergGroup.evaluate _ ε.family (ε.satisfiesFull hI)

@[simp] theorem hom_rootGenerator (hI : RootSubgroupInjectiveStatement.{u})
    (a : q.pinning.rootIndex) (t : k) :
    ε.hom hI (FullSteinbergGroup.rootGenerator _ a t) = ε.family a t :=
  FullSteinbergGroup.evaluate_rootGenerator _ _ _ _ _

/-- The homomorphism `St(k) → St(K)` lies over scalar extension `G(k) → G(K)`. -/
theorem steinbergPoints_hom (hI : RootSubgroupInjectiveStatement.{u})
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    steinbergPoints qK.toDerivedCoverPinning MK (ε.hom hI g) =
      rationalExtend k K G (steinbergPoints q M g) := by
  have e : (steinbergPoints qK.toDerivedCoverPinning MK).comp (ε.hom hI) =
      (rationalExtend k K G).comp (steinbergPoints q M) :=
    FullSteinbergGroup.hom_ext _ fun a t => by
      simp only [MonoidHom.comp_apply, hom_rootGenerator, steinbergPoints_family]
  exact DFunLike.congr_fun e g

/-- The homomorphism `St(k) → St(K)` intertwines the actions of `T(k)` and `T'(K)` through scalar
extension of torus points. -/
theorem hom_ambientAction (hI : RootSubgroupInjectiveStatement.{u})
    (t : rationalPoints p.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    ε.hom hI (ambientFullSteinbergTorusAction q t g) =
      ambientFullSteinbergTorusAction qK.toDerivedCoverPinning (CD := CDK)
        (pK.torusPointMap t) (ε.hom hI g) := by
  have e : (ε.hom hI).comp (ambientFullSteinbergTorusAction q t).toMonoidHom =
      (ambientFullSteinbergTorusAction qK.toDerivedCoverPinning (CD := CDK)
        (pK.torusPointMap t)).toMonoidHom.comp (ε.hom hI) :=
    FullSteinbergGroup.hom_ext _ fun a s => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        ambientFullSteinbergTorusAction_rootGenerator, hom_rootGenerator, family_apply]
      rw [ambientRoot_idx, charEval_torusPointMap]
      congr 1
      simp only [Units.coe_map, map_mul]
      change _ = algebraMap k K ((p.charEval (ambientRoot q a) t : kˣ) : k) * _
      ring
  exact DFunLike.congr_fun e g

/-- The homomorphism `St(k) → St(K)` lies over scalar extension `C(k) → C(K)`. -/
theorem projection_hom (hI : RootSubgroupInjectiveStatement.{u})
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    pinnedFullSteinbergProjection qK.toDerivedCoverPinning.pinning MK (ε.hom hI g) =
      rationalExtend k K C (pinnedFullSteinbergProjection q.pinning M g) := by
  have e : (pinnedFullSteinbergProjection qK.toDerivedCoverPinning.pinning MK).comp (ε.hom hI) =
      (rationalExtend k K C).comp (pinnedFullSteinbergProjection q.pinning M) :=
    FullSteinbergGroup.hom_ext _ fun a t => by
      simp only [MonoidHom.comp_apply, hom_rootGenerator, family_apply,
        pinnedFullSteinbergProjection_rootGenerator]
      have e := ε.rationalExtend_root (idx (qK := qK) a) t
      rw [Equiv.apply_symm_apply] at e
      exact e.symm
  exact DFunLike.congr_fun e g

theorem hom_mem_ker (hI : RootSubgroupInjectiveStatement.{u})
    {z : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)}
    (hz : z ∈ (pinnedFullSteinbergProjection q.pinning M).ker) :
    ε.hom hI z ∈ (pinnedFullSteinbergProjection qK.toDerivedCoverPinning.pinning MK).ker := by
  rw [MonoidHom.mem_ker, projection_hom, (MonoidHom.mem_ker).1 hz, map_one]

/-- The image of a torus word: `h_a(x) ↦ h_{a'}(ε_a x) h_{a'}(ε_a)⁻¹`. -/
theorem hom_torusWord (hI : RootSubgroupInjectiveStatement.{u}) (a : q.pinning.rootIndex)
    (x : kˣ) :
    ε.hom hI (FullSteinbergGroup.torusWord _ a x) =
      FullSteinbergGroup.torusWord _ (idx (qK := qK) a) (ε.unitParam a x) *
        (FullSteinbergGroup.torusWord _ (idx (qK := qK) a) (ε.signUnit a))⁻¹ := by
  have hA := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := K)
    (chevalleySteinbergData CDK .atLeastTwo)).1.1
  have e1 : ε.unitParam a (-1) = -ε.signUnit a := by
    ext
    simp [coe_unitParam]
  rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [hom_rootGenerator]
  rw [SteinbergPresentationData.torusWord, weylWord_family, weylWord_family, e1]
  exact SteinbergPresentationData.weylWord_mul_weylWord_neg_eq_torusWord hA _ _ _

theorem torusWord_one_K (α : qK.toDerivedCoverPinning.pinning.rootIndex) :
    FullSteinbergGroup.torusWord (F := K) (chevalleySteinbergData CDK .atLeastTwo) α 1 = 1 := by
  have hA := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := K)
    (chevalleySteinbergData CDK .atLeastTwo)).1.1
  rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.torusWord,
    SteinbergPresentationData.weylWord_neg_of_additive _ _ hA, mul_inv_cancel]

theorem sign_idx_simple (i : q.pinning.base.support) :
    ε.sign (idx (qK := qK) (i : q.pinning.rootIndex)) = 1 :=
  ε.sign_simple _ ((qK.coverPinning.simple_iff _).2 (by rw [Equiv.apply_symm_apply]; exact i.2))

/-- On a simple root the image of a torus word is the torus word at the image parameter. -/
theorem hom_torusWord_simple (hI : RootSubgroupInjectiveStatement.{u})
    (i : q.pinning.base.support) (x : kˣ) :
    ε.hom hI (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x) =
      FullSteinbergGroup.torusWord _ (idx (qK := qK) (i : q.pinning.rootIndex))
        (Units.map (algebraMap k K).toMonoidHom x) := by
  have hs : ε.signUnit (i : q.pinning.rootIndex) = 1 := by
    rw [signUnit, ε.sign_idx_simple i, map_one]
  rw [hom_torusWord, hs, torusWord_one_K, inv_one, mul_one]
  congr 1
  rw [unitParam, hs, one_mul]

omit ε in
/-- The base-changed quadratic form takes the same value at the coroot of a matched root. -/
theorem form_coroot_idx (Q : WeylInvariantQuadraticForm p) (a : q.pinning.rootIndex) :
    (Q.baseChange pK).form (pK.pinning.rootDatum.coroot
        (qK.toDerivedCoverPinning.indexEquiv (idx (qK := qK) a))) =
      Q.form (p.rootDatum.coroot (q.indexEquiv a)) := by
  change (Q.baseChange pK).form (pK.pinning.rootDatum.coroot (pK.indexEquiv.symm (q.indexEquiv
    (qK.coverPinning.indexEquiv (qK.coverPinning.indexEquiv.symm a))))) = _
  rw [Equiv.apply_symm_apply, ← SplitPinning.BaseChange.cocharacterEquiv_coroot,
    Equiv.apply_symm_apply, WeylInvariantQuadraticForm.baseChange_form_cocharacterEquiv]

omit ε in
/-- In a cover over `K`, the images of two torus words of a root multiply to the image of a
power of a symbol times the image of the torus word of the product. -/
theorem steinbergHom_torusWord_mul {Q : WeylInvariantQuadraticForm p} {δ : BisectorDatum p Q}
    {EK : Type w} [Group EK]
    (SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK)
    (KK : FullKernelData qK.toDerivedCoverPinning MK (Q.baseChange pK))
    (hSK : ∀ z : (pinnedFullSteinbergProjection qK.toDerivedCoverPinning.pinning MK).ker,
      SK.steinbergHom z = SK.extension.inl (KK.symbol z))
    (α : qK.toDerivedCoverPinning.pinning.rootIndex) (u v : Kˣ) :
    SK.steinbergHom (FullSteinbergGroup.torusWord _ α u) *
        SK.steinbergHom (FullSteinbergGroup.torusWord _ α v) =
      SK.extension.inl (MilnorK2.symbol K u v ^ (Q.baseChange pK).form
          (pK.pinning.rootDatum.coroot (qK.toDerivedCoverPinning.indexEquiv α))) *
        SK.steinbergHom (FullSteinbergGroup.torusWord _ α (u * v)) := by
  have e1 : FullSteinbergGroup.torusWord (chevalleySteinbergData CDK .atLeastTwo) α u *
      FullSteinbergGroup.torusWord _ α v =
      FullSteinbergGroup.torusDefect _ α u v * FullSteinbergGroup.torusWord _ α (u * v) := by
    rw [FullSteinbergGroup.torusDefect, SteinbergPresentationData.torusDefectWord,
      inv_mul_cancel_right]
  rw [← map_mul, e1, map_mul, ← KK.symbol_torusDefect α u v]
  congr 1
  exact hSK ⟨_, torusDefect_mem_ker _ MK α u v⟩

/-- On the kernel of `St(k) → C(k)`, a cover over `K` composed with `St(k) → St(K)` is the
change of field `K₂(k) → K₂(K)` of the symbol. -/
theorem steinbergHom_hom_ker (hI : RootSubgroupInjectiveStatement.{u})
    {Q : WeylInvariantQuadraticForm p} {δ : BisectorDatum p Q} {EK : Type w} [Group EK]
    (SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK)
    (Kk : FullKernelData q M Q)
    (KK : FullKernelData qK.toDerivedCoverPinning MK (Q.baseChange pK))
    (hSK : ∀ z : (pinnedFullSteinbergProjection qK.toDerivedCoverPinning.pinning MK).ker,
      SK.steinbergHom z = SK.extension.inl (KK.symbol z))
    (z : (pinnedFullSteinbergProjection q.pinning M).ker) :
    SK.steinbergHom (ε.hom hI z) =
      SK.extension.inl (MilnorK2.map (algebraMap k K) (Kk.symbol z)) := by
  have e := Kk.ker_hom_ext
    (f := (SK.steinbergHom.comp (ε.hom hI)).comp
      (pinnedFullSteinbergProjection q.pinning M).ker.subtype)
    (g := SK.extension.inl.comp ((MilnorK2.map (algebraMap k K)).comp Kk.symbol))
    (fun α a b => ?_)
  · exact DFunLike.congr_fun e z
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Kk.symbol_torusDefect]
  set s₀ := ε.signUnit α
  set x := Units.map (algebraMap k K).toMonoidHom a
  set y := Units.map (algebraMap k K).toMonoidHom b
  set m' := (Q.baseChange pK).form (pK.pinning.rootDatum.coroot
    (qK.toDerivedCoverPinning.indexEquiv (idx (qK := qK) α)))
  set H : Kˣ → EK := fun u =>
    SK.steinbergHom (FullSteinbergGroup.torusWord _ (idx (qK := qK) α) u)
  have hH : ∀ u v, H u * H v = SK.extension.inl (MilnorK2.symbol K u v ^ m') * H (u * v) :=
    fun u v => steinbergHom_torusWord_mul SK KK hSK _ u v
  have key := twisted_defect SK.extension.inl (fun c => SK.central ⟨c, rfl⟩) H
    (fun u v => MilnorK2.symbol K u v ^ m') hH s₀ x y
    (by simp only [SteinbergSymbol.map_mul_right, mul_zpow])
  have hxy : ε.unitParam α (a * b) = s₀ * (x * y) := by
    rw [unitParam, map_mul]
  have lhs : SK.steinbergHom (ε.hom hI (FullSteinbergGroup.torusDefect _ α a b)) =
      H (s₀ * x) * (H s₀)⁻¹ * (H (s₀ * y) * (H s₀)⁻¹) * (H (s₀ * (x * y)) * (H s₀)⁻¹)⁻¹ := by
    change SK.steinbergHom (ε.hom hI (FullSteinbergGroup.torusWord _ α a *
      FullSteinbergGroup.torusWord _ α b * (FullSteinbergGroup.torusWord _ α (a * b))⁻¹)) = _
    simp only [map_mul, map_inv, ε.hom_torusWord, hxy]
    rfl
  rw [lhs, key, map_zpow (MilnorK2.map (algebraMap k K)), MilnorK2.map_symbol,
    ← form_coroot_idx (qK := qK) Q α]
  rfl

section Cover

variable {Q : WeylInvariantQuadraticForm p} {δ : BisectorDatum p Q} {EK : Type w} [Group EK]
  (SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK)
  (hI : RootSubgroupInjectiveStatement.{u})

/-- A homomorphism from a cover over `k` to a cover over `K` that is compatible, through
`St(k) → St(K)` and the change of field of the bisector covers, with the maps from the full
Steinberg groups and from the bisector covers is a change of field. -/
def fieldChangeOfCompat {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E) (f : E →* EK)
    (hs : ∀ g, f (S.steinbergHom g) = SK.steinbergHom (ε.hom hI g))
    (ht : ∀ e, f (S.torusHom e) = SK.torusHom (TorusK2Cover.baseChangeTo pK δ e)) :
    S.FieldChange SK where
  toHom := f
  sign a := ε.sign (idx (qK := qK) a)
  rightHom_toHom x := by
    obtain ⟨g, e, rfl⟩ := S.generated x
    rw [map_mul, hs, ht, map_mul, map_mul, map_mul, SK.rightHom_steinbergHom,
      SK.rightHom_torusHom, S.rightHom_steinbergHom, S.rightHom_torusHom,
      TorusK2Cover.rightHom_baseChangeTo]
    congr 1
    · exact ε.steinbergPoints_hom hI g
    · exact (SplitPinning.BaseChange.rationalExtend_inclusion pK _).symm
  toHom_torusHom := ht
  toHom_steinbergHom_rootGenerator a t := by
    rw [hs, hom_rootGenerator]
    rfl

variable (Kk : FullKernelData q M Q)
  (hker : ∀ z : (pinnedFullSteinbergProjection q.pinning M).ker,
    SK.steinbergHom (ε.hom hI z) =
      SK.extension.inl (MilnorK2.map (algebraMap k K) (Kk.symbol z)))

/-- The homomorphism into a cover over `K` from the pushout over `k` of the full Steinberg group
along the symbol: `K₂(k) → K₂(K)` on the kernel, and `St(k) → St(K)` followed by the map of the
cover on the Steinberg group. -/
def pushoutHom : Kk.Cover →* EK :=
  centralPushoutLift Kk.steinbergExtension Kk.steinbergExtension_central Kk.centerSymbol
    (SK.extension.inl.comp (MilnorK2.map (algebraMap k K))) (SK.steinbergHom.comp (ε.hom hI))
    (fun _ _ => (Subgroup.mem_center_iff.1 (SK.central ⟨_, rfl⟩) _).symm)
    (MonoidHom.ext fun z => (hker z).symm)

theorem pushoutHom_inl (b : MilnorK2 k) :
    ε.pushoutHom SK hI Kk hker (Kk.extension.inl b) =
      SK.extension.inl (MilnorK2.map (algebraMap k K) b) :=
  DFunLike.congr_fun (centralPushoutLift_comp_inl Kk.steinbergExtension
    Kk.steinbergExtension_central Kk.centerSymbol
    (SK.extension.inl.comp (MilnorK2.map (algebraMap k K))) (SK.steinbergHom.comp (ε.hom hI))
    (fun _ _ => (Subgroup.mem_center_iff.1 (SK.central ⟨_, rfl⟩) _).symm)
    (MonoidHom.ext fun z => (hker z).symm)) b

theorem pushoutHom_fromSteinberg
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    ε.pushoutHom SK hI Kk hker (Kk.fromSteinberg g) = SK.steinbergHom (ε.hom hI g) :=
  DFunLike.congr_fun (centralPushoutLift_comp_fromOld Kk.steinbergExtension
    Kk.steinbergExtension_central Kk.centerSymbol
    (SK.extension.inl.comp (MilnorK2.map (algebraMap k K))) (SK.steinbergHom.comp (ε.hom hI))
    (fun _ _ => (Subgroup.mem_center_iff.1 (SK.central ⟨_, rfl⟩) _).symm)
    (MonoidHom.ext fun z => (hker z).symm)) g

/-- The map from the pushout intertwines the action of `T(k)` with conjugation by the change of
field of the bisector cover. -/
theorem pushoutHom_torusAction (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector)
    (x : Kk.Cover) :
    ε.pushoutHom SK hI Kk hker
        (Kk.torusAction ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e) x) =
      SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) * ε.pushoutHom SK hI Kk hker x *
        (SK.torusHom (TorusK2Cover.baseChangeTo pK δ e))⁻¹ := by
  obtain ⟨b, g, rfl⟩ := Kk.exists_eq x
  have hc : SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) *
      SK.extension.inl (MilnorK2.map (algebraMap k K) b) =
      SK.extension.inl (MilnorK2.map (algebraMap k K) b) *
        SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) :=
    Subgroup.mem_center_iff.1 (SK.central ⟨_, rfl⟩) _
  have hconj := SK.conj_steinbergHom (TorusK2Cover.baseChangeTo pK δ e) (ε.hom hI g)
  rw [TorusK2Cover.rightHom_baseChangeTo] at hconj
  rw [FullKernelData.torusAction_apply, map_mul (Kk.torusEndomorphism _), Kk.torusEndomorphism_inl,
    Kk.torusEndomorphism_fromSteinberg]
  simp only [map_mul, pushoutHom_inl, pushoutHom_fromSteinberg]
  rw [ε.hom_ambientAction hI, ← hconj]
  calc _ = SK.extension.inl (MilnorK2.map (algebraMap k K) b) *
        SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) * SK.steinbergHom (ε.hom hI g) *
          (SK.torusHom (TorusK2Cover.baseChangeTo pK δ e))⁻¹ := by group
    _ = SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) *
        SK.extension.inl (MilnorK2.map (algebraMap k K) b) * SK.steinbergHom (ε.hom hI g) *
          (SK.torusHom (TorusK2Cover.baseChangeTo pK δ e))⁻¹ := by rw [hc]
    _ = _ := by group

section Overlap

local instance : ∀ (α : Sort*), DecidableEq α := Classical.decEq

/-- On the restriction of the pushout to the preimage torus, the map from the pushout is the
comparison with the bisector cover followed by its change of field. -/
theorem pushoutHom_comp_pullbackFst (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    (ε.pushoutHom SK hI Kk hker).comp
        (pullbackFst Kk.extension.rightHom (SplitCoverCorootComparison.scInclusion (p := p) (h := h))) =
      (SK.torusHom.comp (TorusK2Cover.baseChangeTo pK δ)).comp
        (SplitCoverCorootComparison.restrictionComparison (Kk.rootData hR) δ) := by
  apply ExtensionCoordinateComparison.hom_ext
    (SplitCoverCorootComparison.rootRestriction Kk.extension (p := p) (h := h))
    (SplitCoverCorootComparison.coordinates q)
    (SplitCoverCorootComparison.rootLift (Kk.rootData hR))
    (SplitCoverCorootComparison.rootLift_base (Kk.rootData hR))
  · intro b
    change ε.pushoutHom SK hI Kk hker (Kk.extension.inl b) =
      SK.torusHom (TorusK2Cover.baseChangeTo pK δ
        (SplitCoverCorootComparison.restrictionComparison (Kk.rootData hR) δ
          ((SplitCoverCorootComparison.rootRestriction Kk.extension (p := p) (h := h)).inl b)))
    rw [pushoutHom_inl, SplitCoverCorootComparison.restrictionComparison_inl,
      TorusK2Cover.baseChangeTo_inl, SK.torusHom_inl]
  · intro i x
    obtain ⟨i', rfl⟩ := qK.coverPinning.simpleEquiv.surjective i
    change ε.pushoutHom SK hI Kk hker (Kk.fromSteinberg (FullSteinbergGroup.torusWord _
        ((qK.coverPinning.simpleEquiv i' : q.pinning.base.support) : q.pinning.rootIndex) x)) =
      SK.torusHom (TorusK2Cover.baseChangeTo pK δ
        (SplitCoverCorootComparison.restrictionComparison (Kk.rootData hR) δ
          (SplitCoverCorootComparison.rootLift (Kk.rootData hR) (qK.coverPinning.simpleEquiv i') x)))
    have key : q.simpleEquiv (qK.coverPinning.simpleEquiv i') =
        pK.simpleEquiv (qK.toDerivedCoverPinning.simpleEquiv i') := by
      apply Subtype.ext
      change q.indexEquiv (qK.coverPinning.indexEquiv i') =
        pK.indexEquiv (pK.indexEquiv.symm (q.indexEquiv (qK.coverPinning.indexEquiv i')))
      rw [Equiv.apply_symm_apply]
    have hidx : idx (qK := qK)
        ((qK.coverPinning.simpleEquiv i' : q.pinning.base.support) : q.pinning.rootIndex) =
          (i' : qK.coverPinning.pinning.rootIndex) :=
      qK.coverPinning.indexEquiv.symm_apply_apply _
    rw [pushoutHom_fromSteinberg, hom_torusWord_simple,
      SplitCoverCorootComparison.restrictionComparison_lift, hidx, SK.steinbergHom_torusWord i',
      key, BisectorDatum.baseChangeTo_torusCorootLift]

end Overlap

/-- On the overlap of the pushout with the bisector cover, the map from the pushout agrees with
the change of field of the bisector cover through the comparison. -/
theorem pushoutHom_comparison (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (x : SplitCoverAssembly.Overlap ((derivedMap (p.derivedCoverChoice d π h)).comp
      Kk.extension.rightHom) (torusMap (p.derivedCoverChoice d π h))) :
    ε.pushoutHom SK hI Kk hker x =
      SK.torusHom (TorusK2Cover.baseChangeTo pK δ ((steinbergData δ Kk hR).comparison x)) := by
  obtain ⟨z, rfl⟩ := (overlapEquiv (p.derivedCoverChoice d π h) Kk.extension).surjective x
  change _ = SK.torusHom (TorusK2Cover.baseChangeTo pK δ
    (SplitCoverCorootComparison.restrictionComparison (Kk.rootData hR) δ
      ((overlapEquiv (p.derivedCoverChoice d π h) Kk.extension).symm
        (overlapEquiv (p.derivedCoverChoice d π h) Kk.extension z))))
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (ε.pushoutHom_comp_pullbackFst SK hI Kk hker hR) z

/-- The homomorphism from the cover over `k` built from the full Steinberg group to a cover
over `K`. -/
def coverHom (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    (steinbergData δ Kk hR).Cover →* EK :=
  (steinbergData δ Kk hR).desc (ε.pushoutHom SK hI Kk hker)
    (SK.torusHom.comp (TorusK2Cover.baseChangeTo pK δ))
    (fun e x => ε.pushoutHom_torusAction SK hI Kk hker e x)
    (fun x => ε.pushoutHom_comparison SK hI Kk hker hR x)

theorem coverHom_steinbergHom (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    ε.coverHom SK hI Kk hker hR ((steinbergCover δ Kk hR).steinbergHom g) =
      SK.steinbergHom (ε.hom hI g) := by
  change (steinbergData δ Kk hR).desc _ _ _ _ ((steinbergData δ Kk hR).rootFactor
    (Kk.fromSteinberg g)) = _
  rw [SplitCoverAssembly.Data.desc_rootFactor, pushoutHom_fromSteinberg]

theorem coverHom_torusHom (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    ε.coverHom SK hI Kk hker hR ((steinbergCover δ Kk hR).torusHom e) =
      SK.torusHom (TorusK2Cover.baseChangeTo pK δ e) :=
  SplitCoverAssembly.Data.desc_torusFactor _ _ _ _ _ e

end Cover

end RootSigns

/-- **Change of field of covers, from the statements it rests on.** Given the base change of
signed root points, the injectivity of the composite `St → C(k) → G(k)` on the subgroups
generated by the root generators of closed positive sets of roots (used over `K`), the
uniqueness of covers, and the presentation, universality and kernel-symbol statements for the
full pinned Steinberg group, every cover over `k` has a change of field to every cover over `K`
attached to the base-changed data, when `k` satisfies Steinberg's condition. -/
theorem fieldChangeExists_of (hA : PinnedSteinbergRootBaseChangeStatement.{u})
    (hI : RootSubgroupInjectiveStatement.{u})
    (hUk : SteinbergTorusCoverUniqueStatement.{u, v, u})
    (hUK : SteinbergTorusCoverUniqueStatement.{u, u, w})
    (hP : PinnedFullSteinbergPresentationStatement.{u})
    (hU : PinnedFullSteinbergUniversalStatement.{u, u})
    (hK : PinnedFullSteinbergKernelSymbolStatement.{u}) :
    SteinbergTorusCover.FieldChangeExistsStatement.{u, v, w} := by
  intro k K _ _ _ G D C _ _ p d π h q CD M Q δ pK qK CDK MK E _ EK _ S SK hk
  have hR := SplitPinning.derivedCoverRootEquivariance.{u}
  obtain ⟨ε⟩ := nonempty_rootSigns M qK MK hA
  let Kk : FullKernelData q M Q := fullKernelData q M hP hU hK hk
  let KK : FullKernelData qK.toDerivedCoverPinning MK (Q.baseChange pK) :=
    fullKernelData qK.toDerivedCoverPinning MK hP hU hK
      (steinbergFieldCondition_baseChange hk)
  have hSK := SteinbergTorusCover.steinbergHom_ker hUK KK hR SK
  have hker := ε.steinbergHom_hom_ker hI SK Kk KK hSK
  obtain ⟨f, hs, ht⟩ := hUk q M δ S (steinbergCover δ Kk hR)
  refine ⟨ε.fieldChangeOfCompat SK hI S ((ε.coverHom SK hI Kk hker hR).comp f.toMonoidHom)
    (fun g => ?_) (fun e => ?_)⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hs, RootSigns.coverHom_steinbergHom]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ht, RootSigns.coverHom_torusHom]

end SteinbergBaseChange

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
