import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Correspondence.FullCorrespondenceProof
import Langlands.Correspondence.ConditionalAssemblyProof
import Langlands.Representation.Classification.TadicSocleIndependence
import Langlands.Representation.Classification.MultisegmentHeadClassificationProof

/-! # Multisegments of the actual GL rows by assembly -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Correspondence PadicField.TopologicalData
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}

/-- Realize an arbitrary full geometric correspondence as an assembly. -/
theorem assemblyOfFull {c : FullMap.{u,t,max u l} K} (hc : IsFullCorrespondence K c) :
    ∃ c₀ : SupercuspidalMap.{u,t,max u l} K,
      IsSupercuspidalCorrespondence K c₀ ∧ IsAssemblyOf K c₀ c := by
  obtain ⟨c₀,h₀,_⟩ := supercuspidalCorrespondence.{u,t,max u l} p K
  obtain ⟨⟨c',h'⟩,w⟩ := conditionalAssembly K c₀ h₀
  have h : c' = c := (fullCorrespondenceStatement p K).unique (w c' h') hc
  exact ⟨c₀,h₀,h ▸ h'⟩

/-- A multisegment read off from any decomposition into uncentered special blocks. -/
def BlockLabel (c₀ : SupercuspidalMap.{u,t,max u l} K) {n : ℕ+}
    (D : WeilDeligneClass.{u,t} K n) (M : K.canonicalTopologicalData.Multisegment.{max u l,u}) :
    Prop :=
  ∃ (r : ℕ) (d m : Fin r → ℕ) (σ : ∀ i, IrreducibleWeilClass.{u,t} K (d i).succPNat),
    Correspondence.IsBlockSum K σ m D ∧ multisegmentOf K c₀ σ m = M

namespace BlockLabel
open AssemblyWellDefined
variable {c₀ : SupercuspidalMap.{u,t,max u l} K} {n : ℕ+} {D : WeilDeligneClass.{u,t} K n}
    {M M' : K.canonicalTopologicalData.Multisegment.{max u l,u}}

local instance fieldTopology : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance groupTopology (a : ℕ) : TopologicalSpace (GeneralLinear a K.Carrier) :=
  K.canonicalGeneralLinearTopology a

theorem exists_label (c₀ : SupercuspidalMap.{u,t,max u l} K) (D : WeilDeligneClass.{u,t} K n) :
    ∃ M, BlockLabel c₀ D M := by
  obtain ⟨r,d,m,σ,h⟩ := exists_isBlockSum K D
  exact ⟨_,r,d,m,σ,h,rfl⟩

theorem degree (b : BlockLabel c₀ D M) : M.degree = (n : ℕ) := by
  obtain ⟨r,d,m,σ,h,rfl⟩ := b
  rw [degree_multisegmentOf,← h.rank_eq]

theorem realize (b : BlockLabel c₀ D M) :
    ∃ A : AutomorphicObject.{u,max u l} K n,
      IsAssembledFrom K c₀ D (automorphicClassOf K A) ∧ M.IsLanglandsHead A.obj := by
  obtain ⟨J,hJ⟩ := exists_isLanglandsHead K M b.degree
  have hirr : J.IsIrreducible := by
    obtain ⟨_,_,_,_,hi,_⟩ := hJ
    exact hi
  obtain ⟨A,⟨e⟩⟩ := exists_automorphicObject.{u,max u l} K (n := n) J hirr
  refine ⟨A,?_,Langlands.Classification.Multisegment.IsLanglandsHead.of_iso hJ (SmoothRep.mkIso e)⟩
  obtain ⟨r,d,m,σ,h,rfl⟩ := b
  exact ⟨r,d,m,σ,h,A,J,rfl,hJ,⟨e⟩⟩

theorem unique (b : BlockLabel c₀ D M) (b' : BlockLabel c₀ D M') : M = M' := by
  obtain ⟨A,hA,j⟩ := b.realize
  obtain ⟨B,hB,k⟩ := b'.realize
  obtain ⟨e⟩ := (automorphicClassOf_eq_iff K A B).mp (isAssembledFrom_unique K c₀ hA hB)
  exact (Langlands.Classification.multisegmentHeadClassification.{u,l} K
    K.canonicalTopologicalData _ _ _ _ _ j k).mpr ⟨SmoothRep.mkIso e⟩

theorem head (b : BlockLabel c₀ D M) {c : FullMap.{u,t,max u l} K}
    (hc : IsAssemblyOf K c₀ c) (A : AutomorphicObject.{u,max u l} K n)
    (hA : c n D = automorphicClassOf K A) : M.IsLanglandsHead A.obj := by
  obtain ⟨B,hB,j⟩ := b.realize
  obtain ⟨e⟩ := (automorphicClassOf_eq_iff K B A).mp
    ((isAssembledFrom_unique K c₀ hB (hc n D)).trans hA)
  exact Langlands.Classification.Multisegment.IsLanglandsHead.of_iso j (SmoothRep.mkIso e)

end BlockLabel

/-- Geometric parameter used to evaluate the Artin correspondence on `φ`. -/
abbrev artinWD (K : PadicField.{u} p) {a : ℕ} (ha : 0 < a)
    (φ : LRep nonarchimedean (localWeilGroup K) a) : WeilDeligneClass.{u,t} K ⟨a,ha⟩ :=
  GLNormalization.parameterDual K (localWDClass K ⟨a,ha⟩ (lClassOf φ))

variable {F : PadicField.{u} p} {E : Extension F}
    {c : FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p))}
    {k : ℕ} {d : Fin k → ℕ} {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {π : MixedSign.Space.{u,max u l} F E (∑ i, d i)} {h : 0 < ∑ i, d i}
    {M : (fieldData F E).Multisegment.{max u l,u}}

/-- Transfer a computation on a parameter with the indicated trace to the
actual representation of the row. -/
theorem HasParameter.head (hp : HasParameter c Y π h) (hc : IsAssemblyOf _ c₀ c)
    (hb : ∀ φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ i, d i),
      (∀ w b, Matrix.trace (φ.val (w,b)).val = ∑ i, Matrix.trace
        ((associatedArtinRep (Y i)).val (standaloneWeilEquiv F E w,b)).val) →
      BlockLabel c₀ (artinWD _ h φ) M) : M.IsLanglandsHead π := by
  let := (fieldData F E).topology
  obtain ⟨φ,hφ,A,hA,⟨e⟩⟩ := hp
  exact Langlands.Classification.Multisegment.IsLanglandsHead.of_iso ((hb φ hφ).head hc A hA) (SmoothRep.mkIso e)

end Langlands.Endoscopy.CoTempered.MixedOperators
