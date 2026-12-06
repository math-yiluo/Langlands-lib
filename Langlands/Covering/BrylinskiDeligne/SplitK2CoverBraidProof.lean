import Langlands.Covering.BrylinskiDeligne.SplitK2CoverNormalizer
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverCorootCocycleProof
import Langlands.GroupScheme.SplitExistence.SteinbergWeylConjugation
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.GroupScheme.Rational.SimpleCorootCoordinates
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Rational.A2OrbitGeneration
import Langlands.KTheory.MilnorK2Finite

/-! # Braid relations for the Tits lifts in the `K₂` cover

This module proves `WeylLiftBraidStatement` of the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverNormalizer` (Brylinski–Deligne, *Central
extensions of reductive groups by K₂*, Proposition 11.4, (11.4.1), printed p. 75, PDF p. 71):
for distinct simple roots `α_i ≠ α_j` and units `a, b`, the alternating products of `ñ_i(a)`
and `ñ_j(b)` with `m = titsBraidExponent i j` factors agree in every cover
`S : SteinbergTorusCover q M δ E`.
The final theorem is `weylLiftBraid`.

## Outline

*In `C(k)`* (section `Pinned`, through the projection `Pr` of the full Steinberg group onto the
rational points of the simply connected cover `C`):

* `exists_projection_conj`: conjugation by `Pr W(l, 1)` carries the images of `x_γ(t)`,
  `x_{−γ}(t)` and `W(γ, s)` to those of `x_{s_l γ}(c t)`, `x_{−s_l γ}(c t)` and
  `W(s_l γ, c s)` with one sign `c`;
* `projection_weylWord_simple_one`: `Pr W(i, 1)` is the pinned Tits lift `n_i`;
* `eq_or_eq_opposite_of_projection_weylWord_eq`: since `C` is simply connected, if
  `Pr W(γ, ε) = Pr W(i, 1)` then `(γ, ε) = (α_i, 1)` or `(−α_i, −1)`.

*In the cover `E`* (namespace `SteinbergTorusCover`):

* `eq_of_central_defect`: two additive families with central quotient that are rescaled alike
  by one conjugation by a factor `z ≠ 1` agree;
* `weylLift_one_conj_rootLift`: `ñ_l(1) x̃_γ(t) ñ_l(1)⁻¹ = x̃_{s_l γ}(c t)` with the sign `c` of
  `C(k)` (over a finite field because `K₂` vanishes, over an infinite field by the rigidity
  lemma, rescaling by `y²` through the torus);
* `weylLift_conj_weylLift`: `ñ_l(x) ñ_γ(s) ñ_l(x)⁻¹ = ñ_{s_l γ}(x^{⟨s_l γ, α_l^∨⟩} c s)`;
* `exists_alternatingWord_conj`: by induction, conjugation by an alternating product of
  `ñ_i(a)`, `ñ_j(b)` carries `ñ_γ(s)` to `ñ_δ(ε a^e b^f s)` with `δ = γ + e α_i + f α_j`,
  and the same `δ`, `ε` describe conjugation in `C(k)` by the alternating product of the
  `Pr W(i, 1)`, `Pr W(j, 1)`.

For the final step in `weylLiftBraid`, write `m = n + 1`. Let `U` be the product of
`alternatingWord ñ_j(b) ñ_i(a) n`, and let `U_C` be the product of
`alternatingWord (Pr W(j, 1)) (Pr W(i, 1)) n`. The left side of the braid relation is `U ñ_j(b)` and the
right side is `ñ_X(x) U`, where `ñ_X(x)` is `ñ_i(a)` for `n` even and `ñ_j(b)` for `n` odd, so
the relation says `U ñ_j(b) U⁻¹ = ñ_X(x)`. The pinned braid relation `titsBraid` gives
`U_C Pr W(j, 1) U_C⁻¹ = Pr W(X, 1)` in `C(k)`. By `exists_alternatingWord_conj`, conjugation by
`U` and `U_C` gives the same root `δ` and sign `ε`, with extra powers of `a` and `b` in `E`.
The conjugate in `C(k)` is `Pr W(δ, ε)`, so `(δ, ε)` is `(α_X, 1)` or `(−α_X, −1)`.
Linear independence of `α_i, α_j` then fixes the exponents `e, f`, and the trijection
`ñ_{−α}(−x⁻¹) = ñ_α(x)` (`SteinbergTorusCover.weylLift_opposite`) closes the second case.

Brylinski–Deligne cite Tits's braid relation for arbitrary representatives
(*Sur les constantes de structure et le théorème d'existence des algèbres de Lie semi-simples*,
§2.4, Proposition 3, relation (14), printed pp. 30–31). Their proof compares the two sides in
`G(k)` and uses compatibility of the sections `ñ` with inversion and conjugation by `N(T)`.
Here `titsBraid` provides the comparison for pinned representatives in `C(k)`, and rigidity
of central defects in `E` gives the conjugation formula `exists_alternatingWord_conj`. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitCoverSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

/-! ### The Weyl words in the rational points of a pinned group -/

section Pinned

variable {k : Type u} [Field k] {C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom]
  (p : SplitPinning C) {CD : ChevalleyLieData p.rootDatum p.base}
  (M : CD.toChevalleyData.ChevGroup k)

private local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

private local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

private local instance : p.rootDatum.IsReduced := p.isReduced

private local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth
private local instance : Mono M.t.hom.hom.left := by
  let : IsClosedImmersion M.t.hom.hom.left := M.isMaximalTorus.2.1
  infer_instance

set_option quotPrecheck false in
local notation "Pr" => pinnedFullSteinbergProjection p M

set_option quotPrecheck false in
local notation "ψ" => rationalPoints.map (p.chevalleyIso M).groupIso.hom

set_option quotPrecheck false in
local notation "opp" => negIndex p.rootDatum

set_option quotPrecheck false in
local notation "St" => FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)

/-- The Chevalley isomorphism `M ≅ C` is injective on rational points. -/
theorem psi_injective : Function.Injective ψ := by
  intro x y hxy
  have h := congrArg (rationalPoints.map (p.chevalleyIso M).groupIso.inv) hxy
  simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id] using h

/-- The image of the root generator `x_α(t)` in `C(k)` is the transported root point. -/
theorem projection_rootGenerator (α : p.rootIndex) (t : k) :
    Pr (FullSteinbergGroup.rootGenerator _ α t) = ψ (M.steinbergX α t) :=
  pinnedFullSteinbergProjection_rootGenerator p M α t

/-- The image of the Weyl word `W(α, a)` in `C(k)` is the transported Weyl word of `M`. -/
theorem projection_weylWord (α : p.rootIndex) (a : kˣ) :
    Pr (FullSteinbergGroup.weylWord _ α a) = ψ (M.steinbergW α a) := by
  simp only [FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul,
    projection_rootGenerator, ChevalleyData.ChevGroup.steinbergW, chevalleySteinbergData_opposite,
    Units.val_inv_eq_inv_val]

/-- `W(α, −a) = W(α, a)⁻¹` in the full Steinberg group. -/
theorem weylWord_neg (α : p.rootIndex) (a : kˣ) :
    FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) α (-a) =
      (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) α a)⁻¹ :=
  (chevalleySteinbergData CD .atLeastTwo).weylWord_neg_of_additive _
    (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := k)
      (chevalleySteinbergData CD .atLeastTwo)).1.1 α a

/-- **Conjugation by the simple Weyl word `W(l, 1)` in `C(k)`**: there is a sign `c` such that
conjugation by the image of `W(l, 1)` carries the images of `x_γ(t)`, `x_{−γ}(t)` and `W(γ, s)`
to those of `x_{s_l γ}(c t)`, `x_{−s_l γ}(c t)` and `W(s_l γ, c s)`. -/
theorem exists_projection_conj (l : p.base.support) (g₀ : p.rootIndex) :
    ∃ c : kˣ, c * c = 1 ∧
      (∀ t : k, Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1) *
          Pr (FullSteinbergGroup.rootGenerator _ g₀ t) *
            (Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1))⁻¹ =
        Pr (FullSteinbergGroup.rootGenerator _ (p.rootDatum.reflectionPerm l g₀) ((c : k) * t))) ∧
      (∀ t : k, Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1) *
          Pr (FullSteinbergGroup.rootGenerator _ (opp g₀) t) *
            (Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1))⁻¹ =
        Pr (FullSteinbergGroup.rootGenerator _ (opp (p.rootDatum.reflectionPerm l g₀))
          ((c : k) * t))) ∧
      (∀ s : kˣ, Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1) *
          Pr (FullSteinbergGroup.weylWord _ g₀ s) *
            (Pr (FullSteinbergGroup.weylWord _ (l : p.rootIndex) 1))⁻¹ =
        Pr (FullSteinbergGroup.weylWord _ (p.rootDatum.reflectionPerm l g₀) (c * s))) := by
  obtain ⟨c, hc, h⟩ := M.exists_weylPoint_conj_steinbergX l g₀
  refine ⟨c, hc, fun t => ?_, fun t => ?_, fun s => ?_⟩
  · rw [projection_weylWord, projection_rootGenerator, projection_rootGenerator,
      M.steinbergW_simple_one, ← map_inv, ← map_mul, ← map_mul, (h t).1]
  · rw [projection_weylWord, projection_rootGenerator, projection_rootGenerator,
      M.steinbergW_simple_one, ← map_inv, ← map_mul, ← map_mul, (h t).2]
  · rw [projection_weylWord, projection_weylWord, projection_weylWord,
      M.steinbergW_simple_one, ← map_inv, ← map_mul, ← map_mul,
      M.conj_steinbergW_of_conj _ c hc h]

/-- The image of the simple Weyl word `W(i, 1)` in `C(k)` is the pinned Tits lift `n_i`: both
are `y x y` for the normalized root point `x` at one and its unique normalizing opposite
factor `y`. -/
theorem projection_weylWord_simple_one (i : p.base.support) :
    Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1) =
      (p.titsNormalizerPoint i : rationalPoints C) := by
  set x := p.normalizedSimpleRootParametrizations i
  have hu : x.unitPoint = ψ (M.steinbergX i 1) := (pinnedSteinbergRoot_simple p M i x 1).symm
  set y := ψ (M.steinbergX (opp (i : p.rootIndex)) (-1)) with hy_def
  have hy : y ∈ (RelativeRoot.subgroup p.inclusion (-(p.rootDatum.root i))).carrier
      (Over.mk (𝟙 _)) := by
    have h1 := pinnedSteinbergRoot_eq_rationalPoint p M (opp (i : p.rootIndex)) (-1)
    rw [SplitPinning.chevalleyRootParametrization_rationalPoint] at h1
    have h2 : -(p.rootDatum.root i) = p.rootDatum.root (opp (i : p.rootIndex)) := by
      rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    rw [h2]
    change pinnedSteinbergRoot p M _ _ ∈ _
    rw [h1]
    exact Subtype.property _
  have hW : Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1) = y * x.unitPoint * y := by
    rw [projection_weylWord, M.steinbergW_eq_opposite, hu, map_mul, map_mul, hy_def]
    simp only [inv_one, Units.val_one]
  have hN : Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1) ∈
      normalizerPoints p.inclusion := by
    rw [projection_weylWord, rationalPoints.map_apply]
    exact (mem_normalizerPoints_transport_iff (p.chevalleyIso M).torusIso
      (p.chevalleyIso M).groupIso (p.chevalleyIso_square M) _).2
        (M.steinbergW_mem_normalizerPoints i 1)
  have hq : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root i) x.unitPoint
      (y, y) := ⟨hy, hy, by rw [← hW]; exact hN⟩
  have heq := x.eq_oppositeFactorPair hq
  change _ = x.reflectionRepresentative.point
  rw [x.reflectionRepresentative_point, ← heq, hW]

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

/-- **The simple Weyl words of a simply connected group are faithful in the parameter**: if
`W(i, ε)` and `W(i, 1)` have the same image in `C(k)` then `ε = 1`. Their quotient is the
coroot point `α_i^∨(ε)`, and for `C` simply connected the simple coroots form a basis of the
cocharacter lattice, so the fundamental weight dual to `α_i^∨` recovers `ε`. -/
theorem eq_one_of_projection_weylWord_eq (hC : IsSimplyConnected C) (i : p.base.support)
    (ε : kˣ) (h : Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) ε) =
      Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1)) : ε = 1 := by
  have hneg : Pr ((chevalleySteinbergData CD .atLeastTwo).weylWord
      (FullSteinbergGroup.rootGenerator _) (i : p.rootIndex) (-1)) =
        (Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1))⁻¹ := by
    rw [← map_inv, ← weylWord_neg]
  have h1 : Pr (FullSteinbergGroup.torusWord _ (i : p.rootIndex) ε) = 1 := by
    rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.torusWord, map_mul, hneg]
    exact mul_inv_eq_one.2 h
  rw [pinnedFullSteinbergProjection_torusWord, SplitPinning.corootHom_hom_hom] at h1
  have h2 : rationalPoints.map p.inclusion (p.simpleCorootPoint i ε) =
      rationalPoints.map p.inclusion 1 := by
    rw [map_one, ← h1]
    rfl
  have h3 := congrArg (p.fundamentalWeightEval (p.simpleCorootSpan_eq_top hC) i)
    (rationalPoints_map_injective_of_mono p.inclusion h2)
  simpa using h3

/-- **A Weyl word with the image of a simple Weyl word** (for `C` simply connected): if the
images of `W(γ, ε)` and `W(i, 1)` in `C(k)` agree, then `γ = α_i` and `ε = 1`, or `γ = −α_i` and
`ε = −1`. -/
theorem eq_or_eq_opposite_of_projection_weylWord_eq (hC : IsSimplyConnected C)
    (i : p.base.support) {g₁ : p.rootIndex} {ε : kˣ}
    (h : Pr (FullSteinbergGroup.weylWord _ g₁ ε) =
      Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1)) :
    (g₁ = i ∧ ε = 1) ∨ (g₁ = opp (i : p.rootIndex) ∧ ε = -1) := by
  have h' := h
  rw [projection_weylWord, projection_weylWord] at h'
  rcases M.eq_or_eq_opposite_of_steinbergW_eq (psi_injective p M h') with rfl | rfl
  · exact Or.inl ⟨rfl, eq_one_of_projection_weylWord_eq p M hC i ε h⟩
  · refine Or.inr ⟨rfl, ?_⟩
    have h2 : Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) (-ε⁻¹)) =
        Pr (FullSteinbergGroup.weylWord _ (i : p.rootIndex) 1) := by
      rw [← h, projection_weylWord, projection_weylWord, ← M.steinbergW_opposite,
        show (-(-ε⁻¹)⁻¹ : kˣ) = ε by simp]
    have h3 := eq_one_of_projection_weylWord_eq p M hC i _ h2
    calc ε = (-(-ε⁻¹))⁻¹ := by simp
      _ = -1 := by rw [h3]; simp

end Pinned

/-! ### Rigidity of additive families with central defect -/

/-- Two additive families `f, g : K → E` whose quotients `f t (g t)⁻¹` are central agree as soon
as one element of `E` rescales both by the same factor `z ≠ 1`: the defect `t ↦ f t (g t)⁻¹` is
additive and invariant under `t ↦ z t`, hence vanishes on `(z - 1) K = K`. -/
theorem eq_of_central_defect {K E : Type*} [Field K] [Group E] {f g : K → E}
    (hf : ∀ s t, f (s + t) = f s * f t) (hg : ∀ s t, g (s + t) = g s * g t)
    (hc : ∀ t, f t * (g t)⁻¹ ∈ Subgroup.center E) (T : E) (z : K) (hz : z ≠ 1)
    (hTf : ∀ t, T * f t * T⁻¹ = f (z * t)) (hTg : ∀ t, T * g t * T⁻¹ = g (z * t)) (t : K) :
    f t = g t := by
  have hcomm : ∀ t x, x * (f t * (g t)⁻¹) = (f t * (g t)⁻¹) * x :=
    fun t x => Subgroup.mem_center_iff.1 (hc t) x
  have hadd : ∀ s t, f (s + t) * (g (s + t))⁻¹ = (f s * (g s)⁻¹) * (f t * (g t)⁻¹) := by
    intro s t
    rw [hf, hg]
    calc f s * f t * (g s * g t)⁻¹ = f s * (f t * (g t)⁻¹) * (g s)⁻¹ := by group
      _ = (f t * (g t)⁻¹) * (f s * (g s)⁻¹) := by rw [hcomm t (f s)]; group
      _ = (f s * (g s)⁻¹) * (f t * (g t)⁻¹) := hcomm s _
  have hz' : ∀ t, f (z * t) * (g (z * t))⁻¹ = f t * (g t)⁻¹ := by
    intro t
    rw [← hTf, ← hTg]
    calc T * f t * T⁻¹ * (T * g t * T⁻¹)⁻¹ = T * (f t * (g t)⁻¹) * T⁻¹ := by group
      _ = f t * (g t)⁻¹ := by rw [hcomm t T, mul_inv_cancel_right]
  have h1 : ∀ u, f ((z - 1) * u) * (g ((z - 1) * u))⁻¹ = 1 := by
    intro u
    have h := hadd ((z - 1) * u) u
    rw [show (z - 1) * u + u = z * u by ring, hz'] at h
    exact mul_eq_right.mp h.symm
  have h2 := h1 (t / (z - 1))
  rw [show (z - 1) * (t / (z - 1)) = t by field_simp [sub_ne_zero.2 hz]] at h2
  exact mul_inv_eq_one.1 h2

/-- Reflection commutes with negation of roots: `s_l(−γ) = −s_l(γ)`. -/
theorem reflectionPerm_negIndex_comm {I R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing I R M N) (l g : I) :
    P.reflectionPerm l (negIndex P g) = negIndex P (P.reflectionPerm l g) := by
  have h1 : ∀ x, P.root (negIndex P x) = -P.root x := fun x => by
    rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  apply P.root.injective
  rw [RootPairing.root_reflectionPerm, h1, h1, map_neg, RootPairing.root_reflectionPerm]

/-- An alternating word of images is the image of the alternating word. -/
theorem alternatingWord_map {A B : Type*} (f : A → B) (x y : A) (n : ℕ) :
    (CoxeterSystem.alternatingWord x y n).map f =
      CoxeterSystem.alternatingWord (f x) (f y) n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ,
      List.concat_eq_append, List.concat_eq_append, List.map_append, ih]
    rfl

/-- Coefficients along two linearly independent vectors are unique. -/
theorem eq_of_smul_add_smul_eq {I V : Type*} [AddCommGroup V] {f : I → V} {i j : I}
    (hij : i ≠ j) (hf : LinearIndepOn ℤ f {i, j}) {u v u' v' : ℤ}
    (h : u • f i + v • f j = u' • f i + v' • f j) : u = u' ∧ v = v' := by
  have h0 := (LinearIndepOn.pair_iff f hij).1 hf (u - u') (v - v') (by
    rw [sub_smul, sub_smul]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel)
  exact ⟨sub_eq_zero.1 h0.1, sub_eq_zero.1 h0.2⟩

section Ambient

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)

/-- The matched root of `G` pairs with the matched coroot of `G` as the roots of the cover do. -/
theorem latticePairing_ambientRoot (α β : q.pinning.rootIndex) :
    latticePairing p.torus (ambientRoot q α) (p.rootDatum.coroot (q.indexEquiv β)) =
      q.pinning.rootDatum.pairing α β := by
  rw [← coverCocharacterMap_coroot, ← RootPairing.root'_coroot_eq_pairing,
    ← root'_coverCocharacterMap]
  change _ = p.rootDatum.toLinearMap _ _
  rw [p.isRootDatum.1]
  rfl

/-- `α(β^∨(y)) = y^⟨α, β^∨⟩` for matched roots and coroots of `G`. -/
theorem charEval_ambientRoot_cocharacterPoint (α β : q.pinning.rootIndex) (y : kˣ) :
    p.charEval (ambientRoot q α)
        (TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.indexEquiv β)) y) =
      y ^ q.pinning.rootDatum.pairing α β := by
  have := p.charEval_torusCocharacterPoint (ambientRoot q α)
    (p.rootDatum.coroot (q.indexEquiv β)) y
  rwa [latticePairing_ambientRoot] at this

/-- `α(α_i^∨(y)) = y^⟨α, α_i^∨⟩` for a simple coroot. -/
theorem charEval_ambientRoot_simpleCoroot (α : q.pinning.rootIndex)
    (i : q.pinning.base.support) (y : kˣ) :
    p.charEval (ambientRoot q α)
        (TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i)) y) =
      y ^ q.pinning.rootDatum.pairing α i :=
  charEval_ambientRoot_cocharacterPoint q α i y

end Ambient

namespace SteinbergTorusCover

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type*} [Group E] (S : SteinbergTorusCover q M δ E)

set_option quotPrecheck false in
local notation "PrC" => pinnedFullSteinbergProjection q.pinning M

/-- Two elements of the cover over the same point of `G(k)` differ by a central element. -/
theorem mul_inv_mem_center_of_rightHom_eq {x y : E}
    (hxy : S.extension.rightHom x = S.extension.rightHom y) : x * y⁻¹ ∈ Subgroup.center E := by
  apply S.central
  rw [S.extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hxy,
    mul_inv_cancel]

/-- Over a finite field the cover is injective: `K₂` of a finite field is trivial. -/
theorem eq_of_rightHom_eq_of_finite [Finite k] {x y : E}
    (hxy : S.extension.rightHom x = S.extension.rightHom y) : x = y := by
  have hk : x * y⁻¹ ∈ S.extension.inl.range := by
    rw [S.extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hxy,
      mul_inv_cancel]
  obtain ⟨b, hb⟩ := hk
  rw [MilnorK2.eq_one_of_finite b, map_one] at hb
  exact mul_inv_eq_one.1 hb.symm

/-- **Conjugation of a root lift by a simple Tits lift.** If conjugation by the image of
`W(l, 1)` in `C(k)` carries the image of `x_γ(t)` to that of `x_{s_l γ}(c t)` for all `t`, then
`ñ_l(1) x̃_γ(t) ñ_l(1)⁻¹ = x̃_{s_l γ}(c t)` in the cover. The two sides lie over the same point
of `G(k)`, so they differ by a central additive defect; over a finite field it vanishes because
`K₂` is trivial, and over an infinite field it is invariant under rescaling by `y²` for a unit
`y ≠ ±1`, through conjugation by `ñ_l(1) γ^∨(y)~ ñ_l(1)⁻¹`. -/
theorem weylLift_one_conj_rootLift (l : q.pinning.base.support) (g₀ : q.pinning.rootIndex)
    (c : kˣ)
    (hC : ∀ t : k, PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1) *
        PrC (FullSteinbergGroup.rootGenerator _ g₀ t) *
          (PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1))⁻¹ =
        PrC (FullSteinbergGroup.rootGenerator _ (q.pinning.rootDatum.reflectionPerm l g₀)
          ((c : k) * t)))
    (t : k) :
    S.weylLift l 1 * S.rootLift g₀ t * (S.weylLift l 1)⁻¹ =
      S.rootLift (q.pinning.rootDatum.reflectionPerm l g₀) ((c : k) * t) := by
  have hrel : ∀ t : k,
      S.extension.rightHom (S.weylLift l 1 * S.rootLift g₀ t * (S.weylLift l 1)⁻¹) =
        S.extension.rightHom
          (S.rootLift (q.pinning.rootDatum.reflectionPerm l g₀) ((c : k) * t)) := by
    intro t
    rw [weylLift, rootLift, rootLift, ← map_inv, ← map_mul, ← map_mul, S.rightHom_steinbergHom,
      S.rightHom_steinbergHom, map_mul, map_mul, map_inv, hC]
  by_cases hk : Finite k
  · exact S.eq_of_rightHom_eq_of_finite (hrel t)
  have hk' : Infinite k := not_finite_iff_infinite.1 hk
  classical
  obtain ⟨y0, hy⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  set y : kˣ := Units.mk0 y0 hy0 with hy_def
  have hz : ((y ^ (2 : ℤ) : kˣ) : k) ≠ 1 := by
    rw [Units.val_zpow_eq_zpow_val, zpow_two, hy_def, Units.val_mk0]
    intro h1
    rcases mul_self_eq_one_iff.1 h1 with h1 | h1
    exacts [hy1 h1, hy2 h1]
  obtain ⟨e, he⟩ := (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom_surjective
    (TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.indexEquiv g₀)) y)
  refine eq_of_central_defect
    (f := fun t => S.weylLift l 1 * S.rootLift g₀ t * (S.weylLift l 1)⁻¹)
    (g := fun t => S.rootLift (q.pinning.rootDatum.reflectionPerm l g₀) ((c : k) * t))
    (fun s t => ?_) (fun s t => ?_) (fun t => S.mul_inv_mem_center_of_rightHom_eq (hrel t))
    (S.weylLift l 1 * S.torusHom e * (S.weylLift l 1)⁻¹) _ hz (fun t => ?_) (fun t => ?_) t
  · rw [← S.rootLift_add]
    group
  · rw [mul_add, S.rootLift_add]
  · have h1 := S.conj_torusHom_rootLift e g₀ t
    rw [he, charEval_ambientRoot_cocharacterPoint, RootPairing.pairing_same] at h1
    calc S.weylLift l 1 * S.torusHom e * (S.weylLift l 1)⁻¹ *
          (S.weylLift l 1 * S.rootLift g₀ t * (S.weylLift l 1)⁻¹) *
            (S.weylLift l 1 * S.torusHom e * (S.weylLift l 1)⁻¹)⁻¹ =
        S.weylLift l 1 * (S.torusHom e * S.rootLift g₀ t * (S.torusHom e)⁻¹) *
          (S.weylLift l 1)⁻¹ := by group
      _ = _ := by rw [h1]
  · rw [S.weylLift_one_conj_torusHom e l, corootSection_simple, ← map_mul,
      S.conj_torusHom_rootLift, map_mul, map_mul, BisectorDatum.rightHom_torusCorootLift, he,
      charEval_ambientRoot_cocharacterPoint, charEval_ambientRoot_cocharacterPoint,
      charEval_ambientRoot_simpleCoroot]
    have hu : y ^ q.pinning.rootDatum.pairing (q.pinning.rootDatum.reflectionPerm l g₀) g₀ *
        (y ^ q.pinning.rootDatum.pairing (l : q.pinning.rootIndex) g₀)⁻¹ ^
          q.pinning.rootDatum.pairing (q.pinning.rootDatum.reflectionPerm l g₀) l =
        y ^ (2 : ℤ) := by
      rw [pairing_reflectionPerm_left, pairing_reflectionPerm_left, RootPairing.pairing_same,
        RootPairing.pairing_same, ← zpow_neg, ← zpow_mul, ← zpow_add]
      congr 1
      ring
    rw [hu]
    congr 1
    ring

/-- **Conjugation of a Weyl lift by a simple Tits lift at one.** Under the hypotheses of
`weylLift_one_conj_rootLift` for `γ` and for `−γ`, with `c² = 1`,
`ñ_l(1) ñ_γ(s) ñ_l(1)⁻¹ = ñ_{s_l γ}(c s)`. -/
theorem weylLift_one_conj_weylLift (l : q.pinning.base.support) (g₀ : q.pinning.rootIndex)
    (c : kˣ) (hc : c * c = 1)
    (hR : ∀ t : k, PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1) *
        PrC (FullSteinbergGroup.rootGenerator _ g₀ t) *
          (PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1))⁻¹ =
        PrC (FullSteinbergGroup.rootGenerator _ (q.pinning.rootDatum.reflectionPerm l g₀)
          ((c : k) * t)))
    (hRo : ∀ t : k, PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1) *
        PrC (FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum g₀) t) *
          (PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1))⁻¹ =
        PrC (FullSteinbergGroup.rootGenerator _
          (negIndex q.pinning.rootDatum (q.pinning.rootDatum.reflectionPerm l g₀))
            ((c : k) * t)))
    (s : kˣ) :
    S.weylLift l 1 * S.weylLift g₀ s * (S.weylLift l 1)⁻¹ =
      S.weylLift (q.pinning.rootDatum.reflectionPerm l g₀) (c * s) := by
  simp only [← reflectionPerm_negIndex_comm] at hRo
  have e1 := S.weylLift_one_conj_rootLift l g₀ c hR
  have e2 := S.weylLift_one_conj_rootLift l _ c hRo
  rw [reflectionPerm_negIndex_comm] at e2
  have hc' : ((c : k))⁻¹ = c := by
    rw [← Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right hc]
  rw [S.weylLift_eq g₀ s, S.weylLift_eq _ (c * s), chevalleySteinbergData_opposite,
    chevalleySteinbergData_opposite,
    show ∀ x y z : E, S.weylLift l 1 * (x * y * z) * (S.weylLift l 1)⁻¹ =
      (S.weylLift l 1 * x * (S.weylLift l 1)⁻¹) * (S.weylLift l 1 * y * (S.weylLift l 1)⁻¹) *
        (S.weylLift l 1 * z * (S.weylLift l 1)⁻¹) from fun x y z => by group,
    e1, e2, Units.val_mul, mul_inv, hc', mul_neg]

/-- **Conjugation of a Weyl lift by a simple Tits lift** (Brylinski–Deligne 11.4):
`ñ_l(x) ñ_γ(s) ñ_l(x)⁻¹ = ñ_{s_l γ}(x^{⟨s_l γ, α_l^∨⟩} c s)`, writing `ñ_l(x) = s_l(x) ñ_l(1)` with
the coroot section `s_l(x)` in the torus part. -/
theorem weylLift_conj_weylLift (l : q.pinning.base.support) (x : kˣ) (g₀ : q.pinning.rootIndex)
    (c : kˣ) (hc : c * c = 1)
    (hR : ∀ t : k, PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1) *
        PrC (FullSteinbergGroup.rootGenerator _ g₀ t) *
          (PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1))⁻¹ =
        PrC (FullSteinbergGroup.rootGenerator _ (q.pinning.rootDatum.reflectionPerm l g₀)
          ((c : k) * t)))
    (hRo : ∀ t : k, PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1) *
        PrC (FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum g₀) t) *
          (PrC (FullSteinbergGroup.weylWord _ (l : q.pinning.rootIndex) 1))⁻¹ =
        PrC (FullSteinbergGroup.rootGenerator _
          (negIndex q.pinning.rootDatum (q.pinning.rootDatum.reflectionPerm l g₀))
            ((c : k) * t)))
    (s : kˣ) :
    S.weylLift l x * S.weylLift g₀ s * (S.weylLift l x)⁻¹ =
      S.weylLift (q.pinning.rootDatum.reflectionPerm l g₀)
        (x ^ q.pinning.rootDatum.pairing (q.pinning.rootDatum.reflectionPerm l g₀) l *
          (c * s)) := by
  have h1 : S.weylLift l x = S.corootSection l x * S.weylLift l 1 := by
    rw [corootSection_eq_mul_inv, inv_mul_cancel_right]
  rw [h1, corootSection_simple,
    show ∀ u v w : E, u * v * w * (u * v)⁻¹ = u * (v * w * v⁻¹) * u⁻¹ from
      fun u v w => by group,
    S.weylLift_one_conj_weylLift l g₀ c hc hR hRo s, conj_torusHom_weylLift,
    BisectorDatum.rightHom_torusCorootLift, charEval_ambientRoot_simpleCoroot]

/-- **Conjugation by an alternating product of Tits lifts.** Conjugation by the alternating
product of `n` factors `ñ_i(a)`, `ñ_j(b)` carries `ñ_γ(s)` to `ñ_δ(ε a^e b^f s)` where
`δ = γ + e α_i + f α_j` and `ε² = 1`; with the same `δ` and `ε`, conjugation by the alternating
product of the images of `W(i, 1)`, `W(j, 1)` in `C(k)` carries the image of `W(γ, s)` to that
of `W(δ, ε s)`. -/
theorem exists_alternatingWord_conj (n : ℕ) :
    ∀ (i j : q.pinning.base.support) (a b : kˣ) (g₀ : q.pinning.rootIndex),
      ∃ (g₁ : q.pinning.rootIndex) (ε : kˣ) (e f : ℤ), ε * ε = 1 ∧
        q.pinning.rootDatum.root g₁ = q.pinning.rootDatum.root g₀ +
          e • q.pinning.rootDatum.root i + f • q.pinning.rootDatum.root j ∧
        (∀ s : kˣ, (CoxeterSystem.alternatingWord (S.weylLift i a) (S.weylLift j b) n).prod *
            S.weylLift g₀ s *
              ((CoxeterSystem.alternatingWord (S.weylLift i a) (S.weylLift j b) n).prod)⁻¹ =
          S.weylLift g₁ (ε * a ^ e * b ^ f * s)) ∧
        (∀ s : kˣ, (CoxeterSystem.alternatingWord
              (PrC (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1))
              (PrC (FullSteinbergGroup.weylWord _ (j : q.pinning.rootIndex) 1)) n).prod *
            PrC (FullSteinbergGroup.weylWord _ g₀ s) *
              ((CoxeterSystem.alternatingWord
                (PrC (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1))
                (PrC (FullSteinbergGroup.weylWord _ (j : q.pinning.rootIndex) 1)) n).prod)⁻¹ =
          PrC (FullSteinbergGroup.weylWord _ g₁ (ε * s))) := by
  induction n with
  | zero =>
    intro i j a b g₀
    refine ⟨g₀, 1, 0, 0, one_mul 1, by simp, fun s => ?_, fun s => ?_⟩
    · simp [CoxeterSystem.alternatingWord]
    · simp [CoxeterSystem.alternatingWord]
  | succ n ih =>
    intro i j a b g₀
    obtain ⟨c, hc, hR, hRo, hW⟩ := exists_projection_conj q.pinning M j g₀
    obtain ⟨g₁, ε, e, f, hε, hroot, hE, hCl⟩ :=
      ih j i b a (q.pinning.rootDatum.reflectionPerm j g₀)
    refine ⟨g₁, ε * c, f,
      e + q.pinning.rootDatum.pairing (q.pinning.rootDatum.reflectionPerm j g₀) j,
      ?_, ?_, fun s => ?_, fun s => ?_⟩
    · rw [mul_mul_mul_comm, hε, hc, one_mul]
    · rw [hroot, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
        pairing_reflectionPerm_left, RootPairing.pairing_same]
      module
    · rw [CoxeterSystem.alternatingWord_succ, List.prod_concat,
        show ∀ u v w : E, u * v * w * (u * v)⁻¹ = u * (v * w * v⁻¹) * u⁻¹ from
          fun u v w => by group,
        S.weylLift_conj_weylLift j b g₀ c hc hR hRo s, hE, zpow_add]
      congr 1
      simp only [mul_comm, mul_assoc, mul_left_comm]
    · rw [CoxeterSystem.alternatingWord_succ, List.prod_concat,
        show ∀ u v w : rationalPoints C, u * v * w * (u * v)⁻¹ = u * (v * w * v⁻¹) * u⁻¹ from
          fun u v w => by group,
        hW s, hCl]
      simp only [mul_assoc]

end SteinbergTorusCover

/-- **Braid relations for the Tits lifts** (Brylinski–Deligne, Proposition 11.4, (11.4.1),
printed p. 75): for distinct simple roots `α_i ≠ α_j` and all units `a, b`, the alternating
products of `ñ_i(a)` and `ñ_j(b)` with `titsBraidExponent i j` factors, starting with
`ñ_i(a)` and with `ñ_j(b)`, are equal. -/
theorem weylLiftBraid : WeylLiftBraidStatement.{u, v} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ S i j hij a b
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨hm, hbraid⟩ := titsBraid k C q.pinning i j
  obtain ⟨n, hn⟩ : ∃ n, q.pinning.titsBraidExponent i j = n + 1 :=
    ⟨q.pinning.titsBraidExponent i j - 1, by omega⟩
  rw [hn] at hbraid ⊢
  have key : ∀ x y : q.pinning.base.support,
      (CoxeterSystem.alternatingWord
        (pinnedFullSteinbergProjection q.pinning M
          (FullSteinbergGroup.weylWord _ (x : q.pinning.rootIndex) 1))
        (pinnedFullSteinbergProjection q.pinning M
          (FullSteinbergGroup.weylWord _ (y : q.pinning.rootIndex) 1)) (n + 1)).prod =
        ((q.pinning.titsAlternatingProduct x y (n + 1) : normalizerPoints q.pinning.inclusion) :
          rationalPoints C) := by
    intro x y
    rw [SplitPinning.titsAlternatingProduct, SubmonoidClass.coe_list_prod, List.map_map,
      alternatingWord_map, Function.comp_apply, Function.comp_apply,
      projection_weylWord_simple_one, projection_weylWord_simple_one]
  have hCb := (key i j).trans ((congrArg _ hbraid).trans (key j i).symm)
  rw [CoxeterSystem.alternatingWord_succ _ _ n, List.prod_concat,
    CoxeterSystem.alternatingWord_succ' _ _ n, List.prod_cons] at hCb
  have hUC := congrArg (fun z => z * ((CoxeterSystem.alternatingWord
    (pinnedFullSteinbergProjection q.pinning M
      (FullSteinbergGroup.weylWord _ (j : q.pinning.rootIndex) 1))
    (pinnedFullSteinbergProjection q.pinning M
      (FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1)) n).prod)⁻¹) hCb
  simp only [mul_inv_cancel_right] at hUC
  obtain ⟨g₁, ε, e, f, -, hroot, hE, hCl⟩ := S.exists_alternatingWord_conj n j i b a j
  have hC1 := (hCl 1).symm.trans hUC
  rw [mul_one] at hC1
  rw [CoxeterSystem.alternatingWord_succ _ _ n, List.prod_concat,
    CoxeterSystem.alternatingWord_succ' _ _ n, List.prod_cons]
  refine mul_inv_eq_iff_eq_mul.1 ?_
  rw [hE b]
  have hij' : (i : q.pinning.rootIndex) ≠ j := fun hh => hij (Subtype.ext hh)
  have hpair : LinearIndepOn ℤ q.pinning.rootDatum.root
      {(i : q.pinning.rootIndex), (j : q.pinning.rootIndex)} :=
    q.pinning.base.linearIndepOn_root.mono (by
      intro x hx
      rcases hx with rfl | hx
      · exact i.2
      · rw [Set.mem_singleton_iff.1 hx]
        exact j.2)
  have hneg : ∀ x, q.pinning.rootDatum.root (negIndex q.pinning.rootDatum x) =
      -q.pinning.rootDatum.root x := by
    intro x
    rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte] at hC1 ⊢
    rcases eq_or_eq_opposite_of_projection_weylWord_eq q.pinning M hC i hC1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hf, he⟩ := eq_of_smul_add_smul_eq hij' hpair (u := 1) (v := 0) (u' := f)
        (v' := 1 + e) (by
          rw [one_smul, zero_smul, add_zero, add_smul, one_smul]
          conv_lhs => rw [hroot]
          abel)
      obtain rfl : f = 1 := hf.symm
      obtain rfl : e = -1 := by omega
      congr 1
      rw [zpow_neg_one, zpow_one, one_mul, mul_comm b⁻¹ a, inv_mul_cancel_right]
    · rw [hneg] at hroot
      obtain ⟨hf, he⟩ := eq_of_smul_add_smul_eq hij' hpair (u := -1) (v := 0) (u' := f)
        (v' := 1 + e) (by
          rw [neg_smul, one_smul, zero_smul, add_zero, add_smul, one_smul, hroot]
          abel)
      obtain rfl : f = -1 := hf.symm
      obtain rfl : e = -1 := by omega
      rw [show (-1 : kˣ) * b ^ (-1 : ℤ) * a ^ (-1 : ℤ) * b = -a⁻¹ by
        rw [zpow_neg_one, zpow_neg_one, neg_one_mul, neg_mul, neg_mul, mul_comm b⁻¹ a⁻¹,
          inv_mul_cancel_right]]
      exact S.weylLift_opposite _ a
  · simp only [hev, ↓reduceIte] at hC1 ⊢
    rcases eq_or_eq_opposite_of_projection_weylWord_eq q.pinning M hC j hC1 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hf, he⟩ := eq_of_smul_add_smul_eq hij' hpair (u := 0) (v := 1) (u' := f)
        (v' := 1 + e) (by
          rw [one_smul, zero_smul, zero_add, add_smul, one_smul]
          conv_lhs => rw [hroot]
          abel)
      obtain rfl : f = 0 := hf.symm
      obtain rfl : e = 0 := by omega
      simp
    · rw [hneg] at hroot
      obtain ⟨hf, he⟩ := eq_of_smul_add_smul_eq hij' hpair (u := 0) (v := -1) (u' := f)
        (v' := 1 + e) (by
          rw [neg_smul, one_smul, zero_smul, zero_add, add_smul, one_smul, hroot]
          abel)
      obtain rfl : f = 0 := hf.symm
      obtain rfl : e = -2 := by omega
      rw [show (-1 : kˣ) * b ^ (-2 : ℤ) * a ^ (0 : ℤ) * b = -b⁻¹ by
        rw [zpow_zero, mul_one, neg_one_mul, neg_mul, ← zpow_add_one,
          show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]]
      exact S.weylLift_opposite _ b

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
