import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram
import Langlands.Endoscopy.SimultaneousTransfer.Reduction

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w z

namespace LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
  (laws : DescentLaws.{u}) (top : Z.TopExists)

/-- The product of the individual transfers in the fixed Haar coordinates. -/
def transfer : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic :=
  LinearMap.pi fun e => (Z.main e).transfer laws (top e)

theorem transfers : (Z.diagram laws).Transfers (Z.rows laws) (Z.transfer laws top) :=
  fun e => (Z.main e).isTransfer laws (top e)

theorem unique (T : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic)
    (h : (Z.diagram laws).Transfers (Z.rows laws) T) : T = Z.transfer laws top := by
  apply LinearMap.ext
  intro x
  funext e
  have ht := transferDescent _ _ (Z.rows laws e) (top e) (Z.determination laws e)
  exact LinearMap.congr_fun (ht.unique (h e) (Z.transfers laws top e)) x

end LocalFamily

/-- Detection on the source via the proper pieces and elliptic inversion. -/
def LocalInjectivityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (laws : RowLaws.{u})
    (Z : LocalFamily.{u,w} F), Z.Compatible → ∀ (A : Z.Grading) (low : Z.LowerExists)
    (top : Z.TopExists),
    let D := Z.diagram laws.toDescentLaws
    let L := Z.layers laws.toDescentLaws A low
    L.SourceGrading → L.ProperDetection → D.EllipticInversion (Z.rows laws.toDescentLaws) →
    Function.Injective (Z.transfer laws.toDescentLaws top)

/-- Both extended and projected images, with the actual proper transfer equations. -/
def LocalRangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (laws : RowLaws.{u})
    (Z : LocalFamily.{u,w} F), Z.Compatible → ∀ (A : Z.Grading) (low : Z.LowerExists)
    (top : Z.TopExists),
    let D := Z.diagram laws.toDescentLaws
    let L := Z.layers laws.toDescentLaws A low
    let m := Z.rows laws.toDescentLaws
    let T := Z.transfer laws.toDescentLaws top
    L.SourceGrading → L.TargetLeading → L.ProperLifting → ∀ {Ω : Type z} [TopologicalSpace Ω]
    (π : D.Regular m → Option Ω), D.LocalComparison m π →
    ∃ U, L.Comparison T U ∧ LinearMap.range U = D.simultaneous ∧ LinearMap.range T = D.projected

/-- Cuspidal transfer with stable cuspidality and all top symmetries. -/
def LocalCuspidalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (laws : RowLaws.{u})
    (Z : LocalFamily.{u,w} F), Z.Compatible → Z.Grading → Z.LowerExists → ∀ (top : Z.TopExists),
    let D := Z.diagram laws.toDescentLaws
    let m := Z.rows laws.toDescentLaws
    ∀ {Ω : Type z} [TopologicalSpace Ω] (π : D.Regular m → Option Ω), D.LocalComparison m π →
    D.cuspidal.map (Z.transfer laws.toDescentLaws top) = D.cuspidalTarget

/-- The simultaneous transfer assertion in these coordinates under the
individual existence, leading term, inversion and gluing inputs. -/
def LocalNonarchimedeanStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (laws : RowLaws.{u})
    (Z : LocalFamily.{u,w} F), Z.Compatible → ∀ (A : Z.Grading) (low : Z.LowerExists),
    Z.TopExists →
    let D := Z.diagram laws.toDescentLaws
    let L := Z.layers laws.toDescentLaws A low
    let m := Z.rows laws.toDescentLaws
    L.SourceGrading → L.TargetLeading → L.ProperDetection → L.ProperLifting →
    D.EllipticInversion m → ∀ {Ω : Type z} [TopologicalSpace Ω]
    (π : D.Regular m → Option Ω), D.LocalComparison m π → NonarchimedeanStatement D m

/-- Reassemble the three assertions without changing the chosen transfers. -/
theorem LocalFamily.nonarchimedean_of_parts
    (inj : LocalInjectivityStatement.{u,w}) (ran : LocalRangeStatement.{u,w,z})
    (cusp : LocalCuspidalStatement.{u,w,z}) : LocalNonarchimedeanStatement.{u,w,z} := by
  intro F _ _ _ _ _ laws Z compatible A low top D L m grading leading detection lifting inversion Ω _ π germs
  obtain ⟨_, _, _, h⟩ := ran laws Z compatible A low top grading leading lifting π germs
  exact ⟨Z.transfer laws.toDescentLaws top, Z.transfers laws.toDescentLaws top,
    Z.unique laws.toDescentLaws top, inj laws Z compatible A low top grading detection inversion,
    h, cusp laws Z compatible A low top π germs⟩

end Langlands.Endoscopy.SimultaneousTransfer
