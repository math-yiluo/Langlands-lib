import Langlands.Endoscopy.CoTempered.StarMatchedRow

/-! # Segment labels for the Weil constituents of the inducing parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l

variable {V : Type t} [Group V] [TopologicalSpace V] {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ}

/-- Irreducible Weil classes represented by bounded parameters with trivial
Deligne action. -/
def StarPlace.UnitaryClass (P : StarPlace.{u,t} V) (b : P.Label) : Prop :=
  ∃ (n : ℕ) (φ : LRep nonarchimedean (weilSubgroup P.F P.E) n),
    TemperedL φ ∧ (∀ d : SL₂, φ.val (1,d) = 1) ∧
    (matrixObject (φ.val.comp (MonoidHom.inl _ SL₂))).IsIrreducible ∧
    matrixConstituents (φ.val.comp (MonoidHom.inl _ SL₂)) = {b}

/-- The indexing of unitary supercuspidal lines by their bounded Weil
classes. The equality fixes the interpretation of each segment label. -/
def StarSegmentData.Indexed {P : StarPlace.{u,t} V} (E : StarSegmentData P S) : Prop :=
  ∃ e : Λ ≃ {b : P.Label // P.UnitaryClass b},
    ∀ δ, matrixConstituents (E.weil δ) = {(e δ).val}

/-- There is a unique segment label for every Weil class used in the
residual parameter, including the class selected by any derivative chain. -/
def StarSegmentIndexStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S),
    A.E.Indexed → Function.Injective (fun δ => matrixConstituents (A.E.weil δ)) ∧
    ∀ {W : Type w} [DecidableEq W]
      (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))))
      (Z : StarRowLabels (L := L) (G := G) (A := A) c),
      Function.Injective Z.Z.f ∧
      (∀ b d, (b,d) ∈ c.X.φ₀ → ∃ δ, Z.Z.f δ = b) ∧
      ∀ C : StarChain c.X.φ₀ c.X.p₀, ∃! δ, Z.Z.f δ = C.ρ

end Langlands.Endoscopy.CoTempered
