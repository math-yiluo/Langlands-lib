import Langlands.Endoscopy.Classification.LateStableEvaluation
import Langlands.Endoscopy.Classification.LatePrincipal
import Langlands.Endoscopy.Classification.LateSmaller

/-! # Individual stable terms on the Hecke fibre of an assembly -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet Late.Supplement

universe u v w i g r o a b m n j t l d e p q z c₁ c₂

namespace Late

/-- The preliminary comparison on the simple data at one transferred test,
with vanishing on the other simple groups. -/
def IsolatedSimple {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {A : CuspidalData.{a}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z E A N) (ψ : LinearParameters A N) (actual expected : ℂ) : Prop :=
  ∃ (I : Type j) (B : HeckeSystem Z I) (C : ℝ → B.Classes) (y : B.Tests)
    (simple : Set I) (i : simple),
    let v := fun d : simple => B.contribution P id C ψ d.val (y d.val)
    B.iota i.val ≠ 0 ∧ v i = actual ∧ (∀ d, d ≠ i → v d = 0) ∧
    HasSum (fun d => B.iota d.val * v d) (B.iota i.val * expected)

/-- Supplementary comparison data for a family of principal tests containing
this test. The standard value is specified at the same member of the family. -/
def Supplement.Defect {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} (places : D.Places)
    {R : PairFactors D.blocks} (h : R.Signs)
    {F : Type} [Field F] [NumberField F] {Y₀ : HeckeStage F}
    (stable : Y₀.D.space →ₗ[ℂ] ℂ) (f₀ : Y₀.D.space) (target : ℂ) : Prop :=
  ∃ (i : D.blocks.Index) (_ : PacketTable.SimpleLifts.Supplementary places i)
    (U : Type p) (M : Type q) (_ : AddCommGroup M) (_ : Module ℂ M) (A : Type z)
    (test : A → Y₀.D.space) (standard : A → ℂ) (a : A)
    (restrict : A → M) (Λ : M →ₗ[ℂ] ℂ) (scale : ℂ)
    (first : U → ℂ) (Y : places.V → System.{j,t,l,d,e})
    (expansion : ∀ v, (Y v).Expansion U M),
    test a = f₀ ∧ standard a = target ∧
    (∀ f, stable (test f) = Slice.scalar (s := D.blocks) (k := x.G.kind) *
      (h.epsilon (arthur D.blocks x.G.kind).val * standard f) - scale * Λ (restrict f)) ∧
    (∀ v, Detects i (places.aux v).localization →
      (Y v).Separates ∧ (Y v).Relation (expansion v).c (expansion v).δ ∧
      (expansion v).Contains first Λ) ∧
    (i.val.degree < x.G.degree → ∃ u, first u ≠ 0) ∧
    (Subsingleton D.blocks.Index →
      (∀ v a b, (places.aux v).localization.family.iso.r a b → a = b) →
      (∃ pull : A → U, ∀ f, standard f = first (pull f) + Λ (restrict f)) ∧
      (∀ mu : M →ₗ[ℂ] ℂ, ∃ f, standard f ≠ mu (restrict f)))

end Late

/-- Evaluate the stable terms at one level, before the ordinary comparison
and the shift by the Arthur element. -/
def LateStableValuesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : PacketTable.SimpleLifts.Assembly places),
    let Γ := A.globalization
    ∀ (R : PairFactors Γ.blocks) (h : R.Signs)
      {F : Type} [Field F] [NumberField F] [Algebra F Γ.E] {C : CuspidalData.{a}}
      {Z X : HeckeStage F} (P : HeckeParameter Z Γ.E C x.G.degree)
      (j₀ : Late.CuspidalEmbedding Γ.c C) (ranks : HeckeRanks F Γ.E C)
      {J : Type b} (H : HeckeSystem X J) (q₀ : ↥(X.U.CA X.D) → Z.U.CA Z.D)
      (C' : ℝ → H.Classes) {S : Finset (FinitePlace F)}
      (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind H S) (y : H.Tests)
      (T : Late.components Γ.blocks x.G.kind → ℂ),
      let ψ := j₀.parameter Γ.blocks Γ.degree
      let V := H.contribution P q₀ C' ψ
      ranks.Below x.G.degree → P.Separates → Function.Injective P.c → Elliptic C ψ.val.val →
      (∀ d ∈ L.data, d ∉ H.active S → y d = 0) →
      (Late.IsolatedSimple.{a,j} P ψ (V L.original.val (y L.original.val))
        (Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
          (h.epsilon (Late.arthur Γ.blocks x.G.kind).val * T 0)) ∨
        Late.Supplement.Defect.{u,v,w,i,g,r,o,j,t,l,d,e,p,q,z} places h
          (Y₀ := H.Y L.original.val) (V L.original.val) (y L.original.val) (T 0)) →
      (∀ k : L.data, k ≠ L.original → ∃ Q : Late.ProductFibre P ranks ψ,
        Nonempty (Q.Dictionary.{a,c₁,c₂,n} (L.orbits.parts k)
          (fun p => parityCharacter (Late.splitParity R (L.vector k p)))
          (fun p => T (L.orbits.element k p))) ∧ HasSum Q.term (V k.val (y k.val))) →
      L.Values R h y (fun d => V d (y d)) T

end Langlands.Endoscopy.Classification
