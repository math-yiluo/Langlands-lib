import Langlands.Stabilization.Geometric.StableBlockFamily

/-! # The stable trace of singular block families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u v w r
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests GeometricRange LeviMeasuredPlaces GermTensor LeviFamily
attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : Z.Character} {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {K₀ : ArchCompact Z V} {φ : V → HaarFrame.{u}} {hξ : ξ.IsUnitary} {U : HaarFamily Z V}
    {ζ : W.Character} {K : ArchCompact W V} {frame : V → HaarFrame.{u}} {hζ : ζ.IsUnitary}
    {P : HaarFamily W V} {l : GlobalLeviEmbedding M G}
    {M₀ G₀ : GroupScheme (Spec (CommRingCat.of F))} {m : M₀ ⟶ G₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : V → EndoscopicHeights E}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}

local instance blockTraceDecidableEq : DecidableEq V := fun _ _ => Classical.propDecidable _
local notation "H" => heckeProducts ξ hV K₀
local notation "σ" => U.transfer K₀ φ hξ
local notation "s" => ellipticPlaces m a
local notation "O" => P.fibreTests K frame hζ

variable (D : ∀ δ : ↥B.Δ, StableFamilyData m a (U.transfer K₀ φ hξ)
      (∀ i, BlockDist frame hζ K P δ.val.1 i))
    (N : B.RegularNormalization) (hw : P.OnLifts N)
    (hp : ∀ i, (ellipticPlaces m a) ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    (A : CoefficientFamilies.{u,v,w,r} B) {I : Type*}
    (Y : TraceExpansion (F := F) ⟨M,W,ζ,V,hecke ζ V hV ((centralHeight W).2.2.2 V) K,B,A⟩ I)
    (h : M.toMultipleGroup.IsQuasiSplit)

/-- Apply each prescribed stable basis distribution to its own family. -/
def blockVector : (H).space →ₗ[ℂ] (↥B.Δ → ℂ) :=
  LinearMap.pi fun δ => blockFamily (δ := δ) (D δ) N hw hp c

/-- Extend the stable trace to these vectors. Its value on represented
cuspidal vectors is computed by `blockTrace_of_cuspidal`. -/
def blockTrace : (H).space →ₗ[ℂ] ℂ :=
  (Y.hatStable h).comp (blockVector D N hw hp c)

variable (J : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (b : ∀ i, Factors ξ K₀ i →ₗ[ℂ] (P.fibreTests K frame hζ i).Q)
    (hb : ∀ i x, (measuredPlaces K frame hζ).rowCompact (P.fibreRows K frame hζ) i (b i x))
    (L : ∀ i, Submodule ℂ (P.fibreTests K frame hζ i).Q)

section General
variable (J' : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (d : ∀ v : ↥(ellipticPlaces m a), J' v →ₗ[ℂ] (P.fibreTests K frame hζ v).Q)
    (hd : ∀ (v : ↥(ellipticPlaces m a)) x,
      (measuredPlaces K frame hζ).rowProjected l (P.fibreRows K frame hζ) v (d v x))
    (hD : ∀ δ, BlockMatch (δ := δ) (D δ) J J' b d)
    (g : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l (ellipticPlaces m a))
    (hg : ∀ f (hf : ∀ i, f i ∈ J i) (hu : ∃ i, unstableAt K₀ U i (f i)),
      g ⟨(heckeProducts ξ hV K₀).prod f,U.unstable_mem hV K₀ φ hξ J f hf hu⟩ =
        P.placeClass K frame hζ l (ellipticPlaces m a) J' b d hb hd f)

include hD hg in
theorem blockVector_apply (x : U.unstableSource hV K₀ φ hξ J) :
    blockVector D N hw hp c x.val = leviVector frame hζ l (s) hp c N hw (g x) := by
  funext δ
  exact blockFamily_apply (δ := δ) (D δ) J J' b d hb hd (hD δ) g hg N hw hp c x

end General

include Y in
/-- Simultaneous representation gives finite coefficient support even at
singular arguments. Only the support input of the trace expansion is used. -/
theorem blockVector_finite (f : (H).space) (x : P.LeviQ K frame hζ l (s))
    (e : blockVector D N hw hp c f = leviVector frame hζ l (s) hp c N hw x)
    (hx : x ∈ P.cuspidalLevi K frame hζ l (s) hp c N L hw) :
    (Function.support fun δ : ↥B.Δ => A.stable orbital h δ * blockVector D N hw hp c f δ).Finite := by
  obtain ⟨g,_,eg⟩ := leviVector_represent frame hζ l (s) hp c N hw L x hx
  have hf := (((geometricExpansion A).1 orbital Y.support).2.2.2.1 g).2.2
  refine (hf.preimage (Subtype.val_injective (p := (· ∈ B.Δ))).injOn).subset ?_
  intro δ hδ
  rw [Function.mem_support,e,← eg δ] at hδ
  exact hδ

variable (hy : Y.StableInput h)
    (hL : TraceProducts.cuspidal (P.cuspProducts K frame hζ l (ellipticPlaces m a) hp c L hV) ≤
      TraceProducts.cuspidal Y.tests)

include hy hL in
theorem blockTrace_of_cuspidal (f : (H).space) (x : P.LeviQ K frame hζ l (s))
    (e : blockVector D N hw hp c f = leviVector frame hζ l (s) hp c N hw x)
    (hx : x ∈ P.cuspidalLevi K frame hζ l (s) hp c N L hw) :
    blockTrace D N hw hp c A Y h f = leviTrace frame hζ l (s) hp c N A Y h hw x ∧
    blockTrace D N hw hp c A Y h f =
      ∑ᶠ δ : ↥B.Δ, A.stable orbital h δ * blockVector D N hw hp c f δ ∧
    ∀ g ∈ TraceProducts.cuspidal Y.tests,
      B.stablyNull.mkQ g = restrictLevi frame hζ l (s) hp c N hw x →
        blockTrace D N hw hp c A Y h f = Y.trace.residual h g := by
  have eq : blockTrace D N hw hp c A Y h f = leviTrace frame hζ l (s) hp c N A Y h hw x :=
    congrArg (Y.hatStable h) e
  refine ⟨eq,eq.trans ?_,fun g hc hg => eq.trans ?_⟩
  · rw [e]
    exact leviTrace_apply frame hζ l (s) hp c N hw L A Y h hy hL x hx
  · exact leviTrace_representative frame hζ l (s) hp c N hw A Y h hy x g hc hg

variable (C : ∀ i, Submodule ℂ (Factors ξ K₀ i))
    (bc : ∀ i f, f ∈ J i → f ∈ C i → b i f ∈ L i)

local notation "R" => P.fibreRows K frame hζ
local notation "T" => measuredPlaces K frame hζ
local notation "S" => U.stableTwoSource hV K₀ φ hξ J C

include bc in
/-- The auxiliary map supplies a simultaneous cuspidal representative on the
unstable two-place space, using the full local zero spaces for exceptions. -/
theorem auxiliary_blockVector (d : ∀ v : ↥(s), J v →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : ↥(s)) x, (T).rowProjected l (R) v (d v x))
    (dc : ∀ (v : ↥(s)) (f : J v), f.val ∈ C v → d v f ∈ L v)
    (hD : ∀ δ, BlockMatch (δ := δ) (D δ) J J b d) (x : (S)) :
    let y := auxiliaryClass hV K₀ J K frame hζ P l (s) b d hb hd ⟨x.val,x.property.1.2⟩
    blockVector D N hw hp c x.val = leviVector frame hζ l (s) hp c N hw y ∧
    y ∈ P.cuspidalLevi K frame hζ l (s) hp c N L hw := by
  let g : U.unstableSource hV K₀ φ hξ J →ₗ[ℂ] P.LeviQ K frame hζ l (s) :=
    (auxiliaryClass hV K₀ J K frame hζ P l (s) b d hb hd).comp (Submodule.inclusion inf_le_left)
  exact ⟨blockVector_apply D N hw hp c J b hb J d hd hD g
      (fun f hf _ => auxiliary_placeClass K frame hζ P l (s) hV K₀ J b hb d hd f hf)
      ⟨x.val,x.property.1.2,x.property.2⟩,
    auxiliary_cuspidal hV K₀ J K frame hζ P l (s) b hb N hw hp c C L bc d hd dc
      ⟨x.val,x.property.1.2⟩ x.property.1.1⟩

include bc in
/-- The principal map uses unstable local exceptions and kills an unstable
ordinary factor. Its image is again represented on the two-place space. -/
theorem principal_blockVector (hk : ∀ i f, unstableAt K₀ U i f → b i f = 0)
    (d : ∀ v : ↥(s), (J v ⊓ LinearMap.ker ((σ) v) : Submodule ℂ (Factors ξ K₀ v)) →ₗ[ℂ] ((O) v).Q)
    (hd : ∀ (v : ↥(s)) x, (T).rowProjected l (R) v (d v x))
    (dc : ∀ (v : ↥(s)) (f : ↥(J v ⊓ LinearMap.ker ((σ) v) : Submodule ℂ (Factors ξ K₀ v))),
      f.val ∈ C v → d v f ∈ L v)
    (hD : ∀ δ, BlockMatch (δ := δ) (D δ) J (fun i => J i ⊓ LinearMap.ker ((σ) i)) b d)
    (x : (S)) :
    let y := principalClass hV K₀ φ hξ U J K frame hζ P l (s) b d hb hk hd
      ⟨x.val,x.property.1.2,x.property.2⟩
    blockVector D N hw hp c x.val = leviVector frame hζ l (s) hp c N hw y ∧
    y ∈ P.cuspidalLevi K frame hζ l (s) hp c N L hw := by
  let g := principalClass hV K₀ φ hξ U J K frame hζ P l (s) b d hb hk hd
  let z : U.unstableSource hV K₀ φ hξ J := ⟨x.val,x.property.1.2,x.property.2⟩
  exact ⟨blockVector_apply D N hw hp c J b hb
      (fun i => J i ⊓ LinearMap.ker ((σ) i)) d hd hD g
      (principal_placeClass K frame hζ P l (s) hV K₀ φ hξ U J b hb hk d hd) z,
    principal_cuspidal hV K₀ φ hξ U J K frame hζ P l (s) b hb N hw hp c C L bc hk d hd dc
      z x.property.1.1⟩

end Langlands.Stabilization.Geometric.HaarFamily
