import Langlands.Endoscopy.Weighted.InducedFaceIso
import Langlands.Endoscopy.Weighted.LocalFaceIsoCharacters

/-! # Retained local models with arbitrary rational class coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S}
namespace InducedBlocks

/-- A retained local family with a complex coefficient for each rational class. -/
structure ClassModel (B : InducedBlocks.{u,x,y} ρ R e) (b : RegularParameter π ρ S) where
  C : LocalLevi π B.datum.η B.datum.T
  U : LocalLieFamily C (B.datum.frame e)
  pinning : C.Integral
  standard : U.Standard
  coeff : LeviClasses (U.y (B.datum.restrict.map b)) → ℂ
  keep : B.keep = U.leviBlock pinning B.directions B.invariant (B.datum.restrict.map b) coeff

variable {B : InducedBlocks.{u,x,y} ρ R e} {b : RegularParameter π ρ S}

def KeptModel.classModel (K : B.KeptModel b) : B.ClassModel b :=
  ⟨K.C, K.U, K.pinning, K.standard, fun _ => 1, K.keep⟩

namespace ClassModel
variable (K : B.ClassModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.ClassModel b)

/-- Geometric matching includes character restrictions in the common integral
lattice, and transport of the coefficients along the rational class bijection. -/
structure Match where
  ν : cocharacterLattice K.C.P.torus
  zeros : (K.C.direction ν).zeros = A.roots
  face : K.U.FaceIso K.pinning ν (A.contains.trans zeros.ge) (B.datum.restrict.map b)
    K'.U (B'.datum.restrict.map b)
  levi : face.PreservesLevi
  characters : ∀ χ, B.datum.restrict.e (LeviHeight.restrict K.C.P K.C.L χ) =
    B'.datum.restrict.e (LeviHeight.restrict K'.C.P K'.C.L (characterRestrict levi.iso.hom χ))
  coeff : ∀ c, K'.coeff (face.classes c) = K.coeff c

variable {K A K'} (Q : K.Match A K')

theorem Match.heights : Q.face.Heights := by
  apply Q.levi.heights
  · rw [B'.datum.flat_push, B.datum.flat_push, B'.datum.push_base, B.datum.push_base]
  · intro v χ
    change e v.val (ratMap D.X (B.datum.restrict.e (LeviHeight.restrict K.C.P K.C.L χ))) =
      e v.val (ratMap D.X (B'.datum.restrict.e (LeviHeight.restrict K'.C.P K'.C.L
        (characterRestrict Q.levi.iso.hom χ))))
    rw [Q.characters]

include Q in
theorem Match.value : B'.keep.value ⊤ = B.keep.value A := by
  have hf : relativeFlat (B.datum.frame e) B.datum.η B.datum.T (K.C.direction Q.ν).zeros =
      relativeFlat (B'.datum.frame e) B'.datum.η B'.datum.T Set.univ := by
    rw [Q.zeros]
    exact B.datum.relative_nodeAt A B'.datum e
  rw [K'.keep, K.keep, LocalLieFamily.leviBlock_value_top]
  exact (Q.face.value K.standard K'.standard hf Q.heights K.coeff K'.coeff Q.coeff).trans
    (K.U.faceLeviValue_eq_localLeviValue K.pinning Q.ν (A.contains.trans Q.zeros.ge)
      (B.datum.restrict.map b) K.coeff A Q.zeros)

end ClassModel
end InducedBlocks

namespace InducedBlockFamily
variable {h : InvariantCut σ M} (I : InducedBlockFamily.{u,x,y} h E e)
  (he : InvariantFrame σ e) {b : RegularParameter π ρ S}

/-- Only strict restrictions use geometric comparisons. -/
def ClassMatched (K : ∀ L R hr, (I.row L R hr).ClassModel b) (he : InvariantFrame σ e) : Prop :=
  ∀ L R (hr : (h.cuts E).Admits L R),
    let B := I.row L R hr
    ∀ A : B.directions.cut.Interval, A ≠ ⊤ →
      Nonempty ((K L R hr).Match A (K (B.datum.liftCut h A) (B.datum.nodeAt A)
        (B.datum.nodeAt_admits h E he hr A)))

theorem compatible_of_classMatched (K : ∀ L R hr, (I.row L R hr).ClassModel b)
    (hk : I.ClassMatched K he) (hrm : I.RemovedCompatible he) : I.Compatible he := by
  intro L R hr B A
  by_cases hA : A = ⊤
  · subst A
    have t : ∀ L' R' (hr' : (h.cuts E).Admits L' R'), L' = L → R' = R →
        (I.row L' R' hr').keep.value ⊤ = B.keep.value ⊤ ∧
        (I.row L' R' hr').remove.value ⊤ = B.remove.value ⊤ := by
      rintro _ _ _ rfl rfl
      exact ⟨rfl, rfl⟩
    exact t _ _ _ (B.datum.liftCut_top h E he hr _) (B.datum.nodeAt_top _)
  · obtain ⟨Q⟩ := hk L R hr A hA
    exact ⟨Q.value, hrm L R hr A hA⟩

end InducedBlockFamily

namespace RootInduction.LocalData.PeelBlocks
variable {A : InducedDiagram E} {L : E.LocalData A π e} {hd : LeviDirections σ M}
  {hc : E.HasChamber} {he : InvariantFrame σ e} (T : PeelBlocks.{u,x,y} L hd hc he)
  (b : RegularParameter π ρ S) (hi : ∀ i, (L.Ui i).Standard)
  (hl : ∀ N hN R hr, (T.lower N hN R hr).U.Standard)

/-- Specialize to coefficient one on all induced rows. -/
theorem equation_of_classMatched {Place : Type*} (P : PlacePartition Place)
    (hk : (T.family b).ClassMatched (fun N R hr => (T.models b hi hl N R hr).classModel) he)
    (hm : (T.family b).RemovedCompatible he)
    (hw : ∀ N, T.original b P P.whole N = T.expansion b P P.whole N)
    (hr : ∀ N, T.original b P P.remove N = T.expansion b P P.remove N)
    (hn : T.remove.value ⊥ ≠ 0) : L.Equation b :=
  T.equation b P ((T.family b).compatible_of_classMatched he _ hk hm) hw hr hn

end RootInduction.LocalData.PeelBlocks
end Langlands.Endoscopy.Weighted
