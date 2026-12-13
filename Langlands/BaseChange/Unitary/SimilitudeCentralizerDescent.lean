import Langlands.BaseChange.Unitary.SimilitudePointDescent
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Descent of geometric centralizer comparisons -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (AlgebraicClosure F)
local notation "lift" => geometricPointMap (k := k) (F := F)
local notation "act" => geometricCoefficientAction (k := k) (F := F)

theorem geometricPointMap_target (j : G ⟶ H) (x : G.affinePoints P) :
    lift H (G.affinePointsTarget j P x) = G.affinePointsTarget j Q (lift G x) :=
  DFunLike.congr_fun
    (G.affinePointsTarget_naturality j
      (CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k))) x

theorem geometricCoefficientAction_target (j : G ⟶ H)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : G.affinePoints Q) :
    act H σ (G.affinePointsTarget j Q x) = G.affinePointsTarget j Q (act G σ x) :=
  DFunLike.congr_fun
    (G.affinePointsTarget_naturality j (CommAlgCat.ofHom (σ.toAlgHom.restrictScalars k))) x

section Stabilizer

variable (θ : G ⟶ G) (x : G.affinePoints (CommAlgCat.of k F))

include θ x

local notation "C" => twistedCentralizer (G.affinePointsTarget θ P) x
local notation "CΩ" => twistedCentralizer (G.affinePointsTarget θ Q) (lift G x)

private theorem mem_geometricCentralizer_iff [IsAffine G.X.left] (a : G.affinePoints P) :
    lift G a ∈ CΩ ↔ a ∈ C := by
  have h := mem_twistedCentralizer (G.affinePointsTarget θ Q) (lift G x) (lift G a)
  rw [h, mem_twistedCentralizer]
  rw [← geometricPointMap_target θ a, ← map_inv, ← map_mul, ← map_mul]
  exact (geometricPointMap_injective G).eq_iff

/-- Scalar extension on the actual twisted centralizer. -/
def centralizerPointMap [IsAffine G.X.left] : C →* CΩ where
  toFun a := ⟨lift G a.val, (mem_geometricCentralizer_iff θ x a.val).2 a.property⟩
  map_one' := Subtype.ext (map_one (lift G))
  map_mul' a b := Subtype.ext (map_mul (lift G) a.val b.val)

@[simp] theorem centralizerPointMap_val [IsAffine G.X.left] (a : C) :
    (centralizerPointMap θ x a).val = lift G a.val := rfl

/-- A coefficient automorphism fixes the test-field point and acts on its geometric stabilizer. -/
def centralizerCoefficientAction (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    CΩ →* CΩ where
  toFun a := ⟨act G σ a.val, by
    rw [mem_twistedCentralizer]
    have ha := (mem_twistedCentralizer (G.affinePointsTarget θ Q) (lift G x) a.val).1 a.property
    simpa only [map_mul, map_inv, geometricCoefficientAction_lift (F := F) G σ x,
      geometricCoefficientAction_target]
      using congrArg (act G σ) ha⟩
  map_one' := Subtype.ext (map_one (act G σ))
  map_mul' a b := Subtype.ext (map_mul (act G σ) a.val b.val)

@[simp] theorem centralizerCoefficientAction_val
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (a : CΩ) :
    (centralizerCoefficientAction θ x σ a).val = act G σ a.val := rfl

@[simp] theorem centralizerCoefficientAction_lift [IsAffine G.X.left]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (a : C) :
    centralizerCoefficientAction θ x σ (centralizerPointMap θ x a) =
      centralizerPointMap θ x a :=
  Subtype.ext (geometricCoefficientAction_lift G σ a.val)

private theorem centralizerPointMap_injective [IsAffine G.X.left] :
    Function.Injective (centralizerPointMap (F := F) θ x) := by
  intro a b hab
  apply Subtype.ext
  apply geometricPointMap_injective (F := F) G
  exact congrArg (fun c : CΩ => c.val) hab

private theorem mem_range_centralizerPointMap_iff [CharZero F] [IsAffine G.X.left] (a : CΩ) :
    a ∈ Set.range (centralizerPointMap θ x) ↔
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        centralizerCoefficientAction θ x σ a = a := by
  constructor
  · rintro ⟨b, rfl⟩ σ
    exact centralizerCoefficientAction_lift θ x σ b
  · intro ha
    obtain ⟨b, hb⟩ := (mem_range_geometricPointMap_iff G a.val).2
      (fun σ => congrArg (fun c : CΩ => c.val) (ha σ))
    have hb' : b ∈ C := (mem_geometricCentralizer_iff θ x b).1 (by
      rw [hb]
      exact a.property)
    exact ⟨⟨b, hb'⟩, Subtype.ext hb⟩

end Stabilizer

section Topology

variable [TopologicalSpace F] [TopologicalSpace (AlgebraicClosure F)]

private local instance centralizerTestPointTopology (A : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (A.affinePoints P) :=
  A.affinePointsTopologicalSpace P

private local instance centralizerGeometricPointTopology (A : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (A.affinePoints Q) :=
  A.affinePointsTopologicalSpace Q

variable [IsAffine G.X.left] [IsAffine H.X.left]
  (θ : G ⟶ G) (ψ : H ⟶ H)
  (x : G.affinePoints (CommAlgCat.of k F)) (y : H.affinePoints (CommAlgCat.of k F))

include θ x

local notation "Cx" => twistedCentralizer (G.affinePointsTarget θ P) x
local notation "Cy" => twistedCentralizer (H.affinePointsTarget ψ P) y
local notation "CxΩ" => twistedCentralizer (G.affinePointsTarget θ Q) (lift G x)
local notation "CyΩ" => twistedCentralizer (H.affinePointsTarget ψ Q) (lift H y)

private theorem continuous_iff_centralizerPointMap
    (h : IsInducing (algebraMap F (AlgebraicClosure F))) {T : Type*} [TopologicalSpace T]
    (f : T → Cx) :
    Continuous f ↔ Continuous (fun t => centralizerPointMap θ x (f t)) := by
  let hf := continuous_iff_geometricPointMap G h (fun t => (f t).val)
  constructor
  · intro hc
    exact (hf.1 (continuous_subtype_val.comp hc)).subtype_mk _
  · intro hc
    exact (hf.2 (continuous_subtype_val.comp hc)).subtype_mk _

include ψ y

/-- An equivariant geometric comparison induces a continuous isomorphism
between the actual stabilizers over the test field. -/
theorem exists_centralizerEquiv_of_geometric [CharZero F]
    (h : IsInducing (algebraMap F (AlgebraicClosure F))) (eΩ : CxΩ ≃ₜ* CyΩ)
    (heΩ : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (a : CxΩ),
      eΩ (centralizerCoefficientAction θ x σ a) = centralizerCoefficientAction ψ y σ (eΩ a)) :
    ∃ e : Cx ≃ₜ* Cy, ∀ a, centralizerPointMap ψ y (e a) = eΩ (centralizerPointMap θ x a) := by
  have hf (a : Cx) : ∃ b : Cy,
      centralizerPointMap ψ y b = eΩ (centralizerPointMap θ x a) := by
    apply (mem_range_centralizerPointMap_iff (F := F) ψ y _).2
    intro σ
    rw [← heΩ σ (centralizerPointMap θ x a), centralizerCoefficientAction_lift]
  have hg (b : Cy) : ∃ a : Cx,
      centralizerPointMap θ x a = eΩ.symm (centralizerPointMap ψ y b) := by
    apply (mem_range_centralizerPointMap_iff (F := F) θ x _).2
    intro σ
    apply eΩ.injective
    rw [heΩ σ, eΩ.apply_symm_apply, centralizerCoefficientAction_lift]
  choose f hf using hf
  choose g hg using hg
  let e : Cx ≃* Cy :=
    { toFun := f
      invFun := g
      left_inv a := centralizerPointMap_injective θ x (by
        rw [hg, hf, eΩ.symm_apply_apply])
      right_inv b := centralizerPointMap_injective ψ y (by
        rw [hf, hg, eΩ.apply_symm_apply])
      map_mul' a b := centralizerPointMap_injective ψ y (by
        rw [map_mul, hf, hf, hf, map_mul, map_mul]) }
  refine ⟨{ toMulEquiv := e
            continuous_toFun := ?_
            continuous_invFun := ?_ }, hf⟩
  · apply (continuous_iff_centralizerPointMap ψ y h f).2
    have hc : Continuous (fun a : Cx => eΩ (centralizerPointMap θ x a)) :=
      eΩ.continuous.comp ((continuous_iff_centralizerPointMap θ x h id).1 continuous_id)
    simpa only [hf] using hc
  · apply (continuous_iff_centralizerPointMap θ x h g).2
    have hc : Continuous (fun b : Cy => eΩ.symm (centralizerPointMap ψ y b)) :=
      eΩ.symm.continuous.comp ((continuous_iff_centralizerPointMap ψ y h id).1 continuous_id)
    simpa only [hg] using hc

end Topology

end Langlands.BaseChange.Unitary
