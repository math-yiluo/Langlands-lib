import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionProof

/-! # The push-out of a split `K₂` cover restricts to Kubota's cover on a root `SL₂`

This file proves `SplitK2Cover.RootKubotaPushoutStatement`.

* `kubotaCoverDescent`: a homomorphism `φ : KubotaCover s → H` that is `ψ ∘ f` on `A`, for a
  homomorphism `f : A →* B` and a homomorphism `ψ : B →* H` with central image, descends to
  `KubotaCover t →* H` for every symbol `t = f ∘ s`, by `(b, g) ↦ ψ(b) · φ(1, g)`. It is `ψ` on
  `B`, agrees with `φ` on the sections, and composes with `kubotaCoverMap s f t` to give `φ`.
* `SplitK2Cover.rootKubotaPushoutHom`: for a homomorphism `f₀` from Kubota's cover for
  `rootKubotaSymbol Q α` to the cover `E` that is the inclusion on `K₂(k)`, the descent of
  `fromCover S s ∘ f₀` along `MilnorK2.lift s`, with `ψ` the inclusion of `A` in the push-out.
* `SplitK2Cover.rootKubotaPushout` applies this construction to the homomorphism supplied by
  `rootKubotaRestriction`, which proves `RootKubotaRestrictionStatement`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne

set_option autoImplicit false

attribute [local instance] Langlands.trivialCoefficientAction

section Descent

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {B : Type w} [CommGroup B]
  {H : Type*} [Group H]
  (s : SteinbergSymbol F A) (f : A →* B) (t : SteinbergSymbol F B)
  (hst : ∀ a b : Fˣ, t a b = f (s a b))
  (φ : KubotaCover s →* H) (ψ : B →* H) (hψ : ∀ (b : B) (x : H), Commute (ψ b) x)
  (hφ : ∀ a : A, φ (inl (kubotaCocycle s) a) = ψ (f a))

/-- The descent of a homomorphism `φ : KubotaCover s →* H` along a homomorphism `f : A →* B` of
coefficient groups, for a symbol `t = f ∘ s`: the homomorphism `(b, g) ↦ ψ(b) · φ(1, g)` from
`KubotaCover t`, where `ψ : B →* H` has central image and `φ` is `ψ ∘ f` on `A`. -/
def kubotaCoverDescent : KubotaCover t →* H where
  toFun x := ψ x.left * φ (sectionMap (kubotaCocycle s) x.right)
  map_one' := by
    change ψ 1 * φ 1 = 1
    rw [map_one, map_one, one_mul]
  map_mul' x y := by
    have hsec := sectionMap_mul (kubotaCocycle s) x.right y.right
    have hc : kubotaCocycle t (x.right, y.right) = f (kubotaCocycle s (x.right, y.right)) := by
      rw [kubotaCocycle_apply, kubotaCocycle_apply, kubotaFactor_map s f t hst]
    change ψ (x.left * (x.right • y.left) * kubotaCocycle t (x.right, y.right)) *
        φ (sectionMap (kubotaCocycle s) (x.right * y.right)) =
      ψ x.left * φ (sectionMap (kubotaCocycle s) x.right) *
        (ψ y.left * φ (sectionMap (kubotaCocycle s) y.right))
    have htriv : x.right • y.left = y.left := rfl
    have hcomm := (hψ y.left (φ (sectionMap (kubotaCocycle s) x.right))).eq
    calc ψ (x.left * (x.right • y.left) * kubotaCocycle t (x.right, y.right)) *
          φ (sectionMap (kubotaCocycle s) (x.right * y.right))
        = ψ x.left * ψ y.left * φ (inl (kubotaCocycle s) (kubotaCocycle s (x.right, y.right)) *
            sectionMap (kubotaCocycle s) (x.right * y.right)) := by
          rw [htriv, hc, map_mul ψ, map_mul ψ, ← hφ, map_mul φ]
          simp only [mul_assoc]
      _ = ψ x.left * (ψ y.left * φ (sectionMap (kubotaCocycle s) x.right)) *
            φ (sectionMap (kubotaCocycle s) y.right) := by
          rw [← hsec, map_mul φ]
          simp only [mul_assoc]
      _ = ψ x.left * φ (sectionMap (kubotaCocycle s) x.right) *
            (ψ y.left * φ (sectionMap (kubotaCocycle s) y.right)) := by
          rw [hcomm]
          simp only [mul_assoc]

theorem kubotaCoverDescent_apply (x : KubotaCover t) :
    kubotaCoverDescent s f t hst φ ψ hψ hφ x =
      ψ x.left * φ (sectionMap (kubotaCocycle s) x.right) :=
  rfl

/-- On `B` the descended homomorphism is `ψ`. -/
@[simp] theorem kubotaCoverDescent_inl (b : B) :
    kubotaCoverDescent s f t hst φ ψ hψ hφ (inl (kubotaCocycle t) b) = ψ b := by
  change ψ b * φ 1 = ψ b
  rw [map_one, mul_one]

/-- On the sections the descended homomorphism agrees with `φ`. -/
@[simp] theorem kubotaCoverDescent_sectionMap (g : SL(2, F)) :
    kubotaCoverDescent s f t hst φ ψ hψ hφ (sectionMap (kubotaCocycle t) g) =
      φ (sectionMap (kubotaCocycle s) g) := by
  change ψ 1 * φ (sectionMap (kubotaCocycle s) g) = φ (sectionMap (kubotaCocycle s) g)
  rw [map_one, one_mul]

/-- Composed with the map `kubotaCoverMap s f t` of Kubota covers, the descended homomorphism is
`φ`. -/
theorem kubotaCoverDescent_comp_kubotaCoverMap :
    (kubotaCoverDescent s f t hst φ ψ hψ hφ).comp (kubotaCoverMap s f t hst) = φ := by
  ext x
  change ψ (f x.left) * φ (sectionMap (kubotaCocycle s) x.right) = φ x
  rw [← hφ, ← map_mul, inl_mul_sectionMap]

end Descent

namespace SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

section PushoutHom

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) (α : q.pinning.rootIndex)
  (f₀ : KubotaCover (rootKubotaSymbol Q α) →* E)
  (hf₀ : ∀ b, f₀ (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) = S.extension.inl b)

/-- The image of `A` in the push-out commutes with every element. -/
theorem commute_extension_inl (a : A) (z : SplitK2CoverPushout.Cover S s) :
    Commute ((SplitK2CoverPushout.extension S s).inl a) z :=
  (Subgroup.mem_center_iff.mp (SplitK2CoverPushout.central S s ⟨a, rfl⟩) z).symm

include hf₀ in
theorem fromCover_comp_inl (b : MilnorK2 k) :
    ((SplitK2CoverPushout.fromCover S s).comp f₀) (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) =
      (SplitK2CoverPushout.extension S s).inl (MilnorK2.lift s b) := by
  rw [MonoidHom.comp_apply, hf₀, SplitK2CoverPushout.fromCover_inl]

/-- The homomorphism from Kubota's cover for `s(a, b)^{−Q(α^∨)}` to the push-out induced by a
homomorphism `f₀` from Kubota's cover for `{a, b}^{−Q(α^∨)}` to `E` that is the inclusion on
`K₂(k)`: the descent of `fromCover S s ∘ f₀` along `MilnorK2.lift s`. -/
def rootKubotaPushoutHom :
    KubotaCover (rootKubotaPushoutSymbol Q α s) →* SplitK2CoverPushout.Cover S s :=
  kubotaCoverDescent (rootKubotaSymbol Q α) (MilnorK2.lift s) (rootKubotaPushoutSymbol Q α s)
    (fun _ _ => rfl) ((SplitK2CoverPushout.fromCover S s).comp f₀)
    (SplitK2CoverPushout.extension S s).inl (commute_extension_inl S s)
    (fromCover_comp_inl S s α f₀ hf₀)

theorem rootKubotaPushoutHom_apply (x : KubotaCover (rootKubotaPushoutSymbol Q α s)) :
    rootKubotaPushoutHom S s α f₀ hf₀ x =
      (SplitK2CoverPushout.extension S s).inl x.left *
        SplitK2CoverPushout.fromCover S s
          (f₀ (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) x.right)) :=
  rfl

theorem rootKubotaPushoutHom_inl (a : A) :
    rootKubotaPushoutHom S s α f₀ hf₀ (inl (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) a) =
      (SplitK2CoverPushout.extension S s).inl a :=
  kubotaCoverDescent_inl _ _ _ _ _ _ _ _ a

theorem rootKubotaPushoutHom_sectionMap (g : SL(2, k)) :
    rootKubotaPushoutHom S s α f₀ hf₀ (sectionMap (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) g) =
      SplitK2CoverPushout.fromCover S s (f₀ (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) g)) :=
  kubotaCoverDescent_sectionMap _ _ _ _ _ _ _ _ g

/-- If `f₀` lies over `rootSL2Hom q M α`, so does the induced homomorphism. -/
theorem rightHom_rootKubotaPushoutHom
    (hπ : ∀ x, S.extension.rightHom (f₀ x) =
      rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x))
    (x : KubotaCover (rootKubotaPushoutSymbol Q α s)) :
    (SplitK2CoverPushout.extension S s).rightHom (rootKubotaPushoutHom S s α f₀ hf₀ x) =
      rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) x) := by
  rw [rootKubotaPushoutHom_apply, map_mul, (SplitK2CoverPushout.extension S s).rightHom_inl,
    one_mul, SplitK2CoverPushout.rightHom_fromCover, hπ, projection_sectionMap,
    projection_apply]

end PushoutHom

/-- The construction of `RootKubotaPushoutStatement` from a homomorphism with the four
properties of `RootKubotaRestrictionStatement`. -/
theorem rootKubotaPushout_of_hom {k : Type u} [Field k]
    {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    {A : Type w} [CommGroup A] (s : SteinbergSymbol k A) (α : q.pinning.rootIndex)
    (f₀ : KubotaCover (rootKubotaSymbol Q α) →* E)
    (hπ : ∀ x, S.extension.rightHom (f₀ x) =
      rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x))
    (hf₀ : ∀ b, f₀ (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) = S.extension.inl b)
    (hup : ∀ t : k, f₀ (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
      (SplitExistence.sl2Upper t)) = S.rootLift α t)
    (hlow : ∀ t : k, f₀ (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
      (SplitExistence.sl2Lower t)) =
        S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t) :
    ∃ f : KubotaCover (rootKubotaPushoutSymbol Q α s) →* SplitK2CoverPushout.Cover S s,
      (∀ x, (SplitK2CoverPushout.extension S s).rightHom (f x) =
        rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) x)) ∧
      (∀ a, f (inl (kubotaCocycle (rootKubotaPushoutSymbol Q α s)) a) =
        (SplitK2CoverPushout.extension S s).inl a) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaPushoutSymbol Q α s))
          (SplitExistence.sl2Upper t)) = SplitK2CoverPushout.rootLift S s α t) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaPushoutSymbol Q α s))
          (SplitExistence.sl2Lower t)) =
        SplitK2CoverPushout.rootLift S s ((chevalleySteinbergData CD .atLeastTwo).opposite α) t) :=
  ⟨rootKubotaPushoutHom S s α f₀ hf₀, rightHom_rootKubotaPushoutHom S s α f₀ hf₀ hπ,
    rootKubotaPushoutHom_inl S s α f₀ hf₀,
    fun t => by rw [rootKubotaPushoutHom_sectionMap, hup]; rfl,
    fun t => by rw [rootKubotaPushoutHom_sectionMap, hlow]; rfl⟩

/-- The push-out along `s` restricts on the `SL₂` of `α` to Kubota's cover for
`s(a, b) ^ (−Q(α^∨))`, with the specified lifts of the two root subgroups. -/
theorem rootKubotaPushout : RootKubotaPushoutStatement.{u, v, w} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ S A _ s α
  obtain ⟨f₀, hπ, hf₀, hup, hlow⟩ := rootKubotaRestriction S α
  exact rootKubotaPushout_of_hom S s α f₀ hπ hf₀ hup hlow

end SplitK2Cover

end Langlands.Covering.BrylinskiDeligne
