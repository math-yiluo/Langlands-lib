import Langlands.Stabilization.Global.HeckeSpectralLabels
import Langlands.Stabilization.Global.HeckeCentralAction

/-! # Automorphic images and one spherical vector for each contributing representation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2700000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.TraceFormula.NormOneLeviInduction
open Langlands.Shimura Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Global
open Spectral HeckeSpectrum HeckeBiInvariant HeckeConstituent HeckeFrobeniusBlocks
open Spectral.AdelicTwist.Stability
universe v w k
namespace HeckeFormImage

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : HeckeData F G} {O : AutomorphicModel D} {T : AdelicTwist F G}
  {π : AdelicOmegaRep.{0,v} T}

local notation "Forms" => FinitePlotSmoothRationalFunctions F G
local notation "act" => finitePlotSmoothRightAction F G
local instance formsGroup : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- A map on an invariant space of forms. The integrated action on the image
preserves the image of each invariant subspace. No simplicity or surjectivity
is imposed on the map. -/
structure Projection (O : AutomorphicModel D) (π : AdelicOmegaRep.{0,v} T) where
  Y : Submodule ℂ Forms
  auto : Y ≤ (adelicAutomorphicSubrepresentation F G D.K O.ρ O.smooth O.commutator
    O.reductive O.faithful O.maximal O.pos).toSubmodule
  stable : O.Invariant Y
  L : Forms →ₗ[ℂ] π.V
  core : Y.map L ≤ π.core
  kernel : O.Invariant (Y ⊓ LinearMap.ker L)
  finite : ∀ k : AdelicGroupPoints F G, infinite F G k = 1 → ∀ f ∈ Y,
    L (act k f) = π.rho k (L f)
  arch : ∀ z : Subgroup.center (AdelicGroupPoints F G), z.val ∈ rationalSubgroup F G →
    ∀ f ∈ Y,
      let a := ofInfinite F G (infinite F G z.val)
      L (act a f) = π.rho a (L f)
  integrated : ∀ W : Submodule ℂ Forms, W ≤ Y → O.Invariant W →
    ∀ h : T.Test, ∀ x ∈ W.map L, π.integrated h x ∈ W.map L

namespace Projection
variable (R : Projection O π)

abbrev Z := R.Y ⊓ LinearMap.ker R.L

theorem words {W : Submodule ℂ Forms} (hw : W ≤ R.Y) (hs : O.Invariant W)
    (a : T.TestAlgebra) : ∀ x : π.core, x.val ∈ W.map R.L → (a • x : π.core).val ∈ W.map R.L := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro x hx
    rw [algebraMap_smul, Submodule.coe_smul_of_tower]
    exact (W.map R.L).smul_mem r hx
  | grade1 h =>
    intro x hx
    change (π.action (FreeAlgebra.ι ℂ h) x).val ∈ W.map R.L
    simp only [AdelicOmegaRep.action, FreeAlgebra.lift_ι_apply]
    exact R.integrated W hw hs h x.val hx
  | mul a b ha hb =>
    intro x hx
    rw [mul_smul]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [add_smul, Submodule.coe_add]
    exact (W.map R.L).add_mem (ha x hx) (hb x hx)

theorem onto (hir : π.IsIrreducible) {W : Submodule ℂ Forms} (hw : W ≤ R.Y) (hs : O.Invariant W)
    (hwz : ¬ W ≤ R.Z) : π.core ≤ W.map R.L := by
  obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp (show ¬ (W : Set Forms) ⊆ R.Z from hwz)
  have hx' : R.L x ∈ W.map R.L := ⟨x, hx, rfl⟩
  let a : π.core := ⟨R.L x, R.core ⟨x, hw hx, rfl⟩⟩
  have ha : a ≠ 0 := fun h => hnx ⟨hw hx, LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩
  have : IsSimpleModule T.TestAlgebra π.core := hir.2
  intro y hy
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective T.TestAlgebra ha (⟨y, hy⟩ : π.core)
  change b • a = (⟨y, hy⟩ : π.core) at hb
  have h := R.words hw hs b a hx'
  rw [hb] at h
  exact h

theorem nonzero {f : Forms} (hf : f ∈ R.Y) (hn : R.L f ≠ 0) : ¬ R.Y ≤ R.Z := by
  intro h
  exact hn (LinearMap.mem_ker.mp (show f ∈ LinearMap.ker R.L from (h hf).2))

theorem constituent (hir : π.IsIrreducible) {f : Forms} (hf : f ∈ R.Y) (hn : R.L f ≠ 0) :
    O.IsConstituent R.Y R.Z := by
  refine ⟨R.auto, ⟨inf_le_left, R.nonzero hf hn⟩, R.stable, R.kernel, ?_⟩
  intro W h₁ h₂ hs
  by_cases hw : W ≤ R.Z
  · exact .inl (le_antisymm hw h₁)
  right
  refine le_antisymm h₂ ?_
  intro x hx
  obtain ⟨y, hy, he⟩ := R.onto hir h₂ hs hw (R.core (show R.L x ∈ R.Y.map R.L from ⟨x, hx, rfl⟩))
  have hxy : x - y ∈ W := h₁ ⟨R.Y.sub_mem hx (h₂ hy), LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
  exact (sub_add_cancel x y) ▸ W.add_mem hxy hy

def coreMap (hir : π.IsIrreducible) {f : Forms} (hf : f ∈ R.Y) (hn : R.L f ≠ 0) :
    CoreMap π R.Y R.Z where
  L := R.L
  kernel _ hx := ⟨fun h => ⟨hx,h⟩, fun h => h.2⟩
  image := R.onto hir le_rfl R.stable (R.nonzero hf hn)
  equivariant := R.finite

theorem realized (hir : π.IsIrreducible) {f : Forms} (hf : f ∈ R.Y) (hn : R.L f ≠ 0) :
    HeckeCentralAction.Realized π O :=
  ⟨R.Y, R.Z, R.constituent hir hf hn, R.coreMap hir hf hn, R.arch⟩

/-- One nonzero vector suffices. The scalar equations modulo the kernel
are required only at almost all finite places. -/
def Eigen {U : HeckeSpectrum F G} {W : Finset (FinitePlace F)} (a : U.Family W)
    (f : Forms) : Prop :=
  f ∈ R.Y ∧ R.L f ≠ 0 ∧ U.FixedMod W R.Z f ∧
  ∀ᶠ p in cofinite, ∀ hp : p ∉ W, ∀ g s, IsDoubleCosetTransversal (U.K p).toSubgroup g s →
    (∑ x ∈ s, act (atOnePlace F G p x) f) - U.eval p (a.value p hp) g • f ∈ R.Z

end Projection

variable {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T₀ : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T₀ K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {N : AdelicSpectralNorms T₀}
  {d : I → ℂ} {O₀ : AutomorphicModel X.D} {Φ : HeckeParameter X E C n}
  {i : I} {V W : Finset (FinitePlace F)} {c : K.Character V}

omit [IsAffineHom X.G.X.hom] in
theorem agrees (R : Projection O₀ (S.rep i)) {a : X.U.CAAt X.D W} {b : X.U.CAAt X.D V}
    {f : FinitePlotSmoothRationalFunctions F X.G} (he : R.Eigen a.val f) (hr : ram ⊆ V)
    (hc : (S.rep i).HasSphericalLabel K V c) (hb : AdelicLevels.Realizes c b.val) :
    classOf a = classOf b := by
  obtain ⟨hf, hn, hfix, he⟩ := he
  have hi := R.constituent (S.irreducible i) hf hn
  let M := R.coreMap (S.irreducible i) hf hn
  apply Subtype.ext
  apply Quotient.sound
  refine he.mono ?_
  intro p hp hw hv
  have hu : p ∉ X.U.bad := fun h => hw (a.val.good h)
  apply X.U.separates p hu
  funext g
  obtain ⟨s, hs⟩ := (X.U.character p hu (a.val.value p hw)).1 g
  have hk : ∀ k ∈ X.U.K p, finitePlotSmoothRightAction F X.G (atOnePlace F X.G p k) f - f ∈ R.Z := by
    intro k hk
    rw [atOnePlace_eq_ofPlace]
    exact hfix _ (X.U.ofPlace_mem_outside hw hk)
  have h₁ := LinearMap.mem_ker.mp (show _ ∈ LinearMap.ker R.L from (hp hw g s hs).2)
  have h₂ := LinearMap.mem_ker.mp (show _ ∈ LinearMap.ker R.L from
    (eigen_mod S hi M hr hc hb hv f hf hk g s hs).2)
  rw [map_sub, map_smul, sub_eq_zero] at h₁ h₂
  exact smul_left_injective ℂ hn (h₁.symm.trans h₂)

/-- The unramified and archimedean GL data on one vector for each
representation with nonzero coefficient. -/
structure Inputs (Φ : HeckeParameter X E C n) (S : AdelicSpectrum.{v,w} T₀ K ram I)
    (N : AdelicSpectralNorms T₀) (d : I → ℂ) (O₀ : AutomorphicModel X.D) where
  forms : ∀ i, d i ≠ 0 → Projection O₀ (S.rep i)
  ident : CanonicalInfinitesimalCharacter F X.G T₀.smooth ≃ (EnvelopingCenter E n →ₐ[ℂ] ℂ)
  size : ∀ i, d i ≠ 0 → ∀ wt, IsHighestWeightCharacter E n wt (ident (S.infinitesimal i)) →
    N.imaginarySize (S.infinitesimal i) = imaginaryInfinitesimalNorm E n wt
  block : ∀ i (hd : d i ≠ 0), ∃ W, ∃ a : X.U.CAAt X.D W, ∃ f, (forms i hd).Eigen a.val f ∧
    ∃ s, Φ.Fits a s ∧ ∀ ψ : LinearParameters C n, ψ.val.val = s →
      IsHighestWeightCharacter E n (Φ.weight ψ) (ident (S.infinitesimal i))

namespace Inputs
variable (H : Inputs Φ S N d O₀)

include H in
theorem realized (hd : d i ≠ 0) : HeckeCentralAction.Realized (S.rep i) O₀ := by
  obtain ⟨_, _, _, ⟨hf, hn, _⟩, _⟩ := H.block i hd
  exact (H.forms i hd).realized (S.irreducible i) hf hn

theorem fits (hd : d i ≠ 0) (hr : ram ⊆ V) {b : X.U.CAAt X.D V}
    (hc : (S.rep i).HasSphericalLabel K V c) (hb : AdelicLevels.Realizes c b.val) :
    ∃ s, Φ.Fits b s ∧ ∀ ψ : LinearParameters C n, ψ.val.val = s →
      IsHighestWeightCharacter E n (Φ.weight ψ) (H.ident (S.infinitesimal i)) := by
  obtain ⟨_, a, _, he, s, hs, hw⟩ := H.block i hd
  exact ⟨s, hs.congr (agrees (H.forms i hd) (a := a) (b := b) he hr hc hb), hw⟩

include H

theorem interval (hd : d i ≠ 0) :
    O₀.IsConstituent (H.forms i hd).Y (H.forms i hd).Z := by
  obtain ⟨_, _, _, ⟨hf, hn, _⟩, _⟩ := H.block i hd
  exact (H.forms i hd).constituent (S.irreducible i) hf hn

theorem alignment (hr : ram ⊆ X.V) (ht : ∀ j, (B.source j).rows.U = X.U) :
    HeckeTransferred.Alignment X B d :=
  ⟨hr, ht, fun i hd => HeckeCentralAction.central (S.rep i) (S.irreducible i) (H.realized hd)⟩

theorem data (hr : ram ⊆ X.V)
    (hm : ∀ᶠ p in cofinite, ∀ h : p ∉ X.U.bad, Nonempty (Cycles Φ h))
    (htw : TwistFormula Φ) (hrigid : Φ.Rigid) (hu : HeckeSpectralImage.LevelUnique Φ O₀) :
    HeckeSpectralLabels.Data Φ S N d O₀ := by
  refine ⟨?_, hm, ⟨?_, hu⟩, htw, hrigid, H.ident, fun i hd => ⟨H.size i hd, ?_⟩⟩
  · intro i hd
    obtain ⟨Y, Z, hi, M, _⟩ := H.realized hd
    exact ⟨Y, Z, hi, ⟨M⟩⟩
  · intro V hv c a ha _ ν hp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    obtain ⟨hd, _, hc⟩ := HeckeConstituent.labels S (show S.part d V ν c i ≠ 0 from hi)
    obtain ⟨s, hs, _⟩ := H.fits hd (hr.trans hv) hc ha
    exact ⟨s, hs⟩
  · intro V hv c b hc hb ψ hψ
    obtain ⟨s, hs, hw⟩ := H.fits hd (hr.trans hv) hc hb
    exact hw ψ (hrigid V b _ s ((Φ.fits_family ψ).congr hψ) hs)

end Inputs
end HeckeFormImage

/-- A single vector in each contributing image supplies the automorphic
interval and transports its GL block and weight data to every occurring label. -/
def HeckeFormImageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{k}} {n : ℕ}
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) {N : AdelicSpectralNorms T}
    {d : I → ℂ} {O : AutomorphicModel X.D} {Φ : HeckeParameter X E C n}
    (H : HeckeFormImage.Inputs Φ S N d O),
    ram ⊆ X.V → (∀ j, (B.source j).rows.U = X.U) →
    (∀ᶠ p in cofinite, ∀ h : p ∉ X.U.bad, Nonempty (Cycles Φ h)) →
    TwistFormula Φ → Φ.Rigid → HeckeSpectralImage.LevelUnique Φ O →
    HeckeTransferred.Alignment X B d ∧ HeckeSpectralLabels.Data Φ S N d O ∧
      ∀ i (hd : d i ≠ 0), O.IsConstituent (H.forms i hd).Y (H.forms i hd).Z

end Langlands.Stabilization.Global
