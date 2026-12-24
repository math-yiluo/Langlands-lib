import Langlands.Endoscopy.CoTempered.MixedColumnGalois
import Langlands.Endoscopy.CoTempered.MixedWeilColumns
import Langlands.Endoscopy.CoTempered.MixedColumnParity
import Langlands.Endoscopy.CoTempered.MixedBlockLabel
import Langlands.Endoscopy.CoTempered.MixedTemperedSignStatement

/-! # Canonical cuspidal columns of an Arthur row and the tempered terminal sign -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure TwistedAubert
open Langlands.Correspondence Langlands.VirtualRepresentation.Weil ExactCoefficients
universe u t l

namespace MixedOperators.RowContext
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E)

/-- The supercuspidal correspondence assembling to the given full correspondence. -/
def cuspidalPart : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)) :=
  (assemblyOfFull r.full).choose

theorem cuspidalPart_spec :
    IsSupercuspidalCorrespondence _ r.cuspidalPart ∧ IsAssemblyOf _ r.cuspidalPart r.c :=
  (assemblyOfFull r.full).choose_spec

/-- The cuspidal realization of infinitesimal Weil classes with its pinned twist. -/
def weilColumns : r.WeilColumns r.cuspidalPart :=
  GeometricColumn.weilColumns r r.cuspidalPart r.cuspidalPart_spec.1
    fun _ B C => r.matched_weilDual _ r.cuspidalPart_spec.1 B C

/-- The label can be computed with any geometric representative and any
supercuspidal correspondence in the given universes. -/
theorem weilColumns_datum {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (B : GeometricColumn.{u,t} b)
    {c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p))}
    (h₀ : IsSupercuspidalCorrespondence _ c₀) :
    r.weilColumns.ρ b = B.datum c₀ := by
  have h : r.cuspidalPart = c₀ :=
    (supercuspidalCorrespondence p _).unique r.cuspidalPart_spec.1 h₀
  exact ((GeometricColumn.ofBasis b).datum_eq r.cuspidalPart B).trans
    (congrArg B.datum h)

/-- Over a fixed extension, any two row contexts give the same cuspidal label map. -/
theorem weilColumns_ρ_eq (s : RowContext.{u,t,l} F E) : r.weilColumns.ρ = s.weilColumns.ρ := by
  funext b
  exact r.weilColumns_datum (GeometricColumn.ofBasis b) s.cuspidalPart_spec.1

/-- Every row satisfies the tempered comparison, given the column Weyl data. -/
theorem temperedComparison_of_columnWeyl (weyl : ColumnWeylStatement.{u,l,u}) :
    r.TemperedComparison :=
  r.weilColumns.tempered r.cuspidalPart_spec.1 r.cuspidalPart_spec.2 weyl

end MixedOperators.RowContext

/-- The column Weyl data imply the comparison from the tempered Arthur row to the
row of the swapped family in AGIKMS Proposition 4.1.3. -/
theorem mixedTemperedSign_of_columnWeyl (weyl : ColumnWeylStatement.{u,l,u}) :
    MixedTemperedSignStatement.{u,t,l} :=
  fun r => r.temperedComparison_of_columnWeyl weyl

end Langlands.Endoscopy.CoTempered
