import Langlands.Global.LocalWavePacketMainTermLimitReductionProof
import Langlands.Global.StandardChamberParametrizationProof
import Langlands.Global.LocalWavePacketMainTermOriginReduction
import Langlands.Global.LocalWavePacketMainTermWallReduction

/-! # Lapid's integrated main-term limit from four properties of intertwining operators

Lapid 2011, §8, p.328: the limit of the integrated main terms of formula (2),
`WavePacketMainTermLimitStatement`, follows from four statements on intertwining operators.

* `wavePacketMainTermFamily_of_intertwining`: the `(G, M)`-family property of the inner products
  of the main term, `WavePacketMainTermFamilyStatement`, from the four statements.
* `WavePacketMainTermLimitIntertwiningReductionStatement` and its proof
  `wavePacketMainTermLimitIntertwiningReduction`: the limit from the four statements. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global

/-- **The `(G, M)`-family property of the main-term inner products from four properties of
intertwining operators.** The first clause of `WavePacketMainTermFamilyStatement` is
`WavePacketMainTermWallStatement`, which `wavePacketMainTermWallReduction` derives from the four
inputs; the second clause is `WavePacketMainTermOriginStatement`, which
`wavePacketMainTermOriginReduction` derives from the first input. -/
theorem wavePacketMainTermFamily_of_intertwining
    (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hCoc : IntertwiningCocycleStatement.{0})
    (hUni : IntertwiningImaginaryUnitarityStatement)
    (hWall : StandardIntertwiningWallShiftStatement) :
    WavePacketMainTermFamilyStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν K hKmax hK D N d rho hsmooth hcalc hρ π hπ μM hμM J J' π'
    hπ' μM' _ hμM' k q v b hv hb k' q' v' b' hv' hb' Ω _ w cw hw mψ ψ coeff DM hψ hcoeff hexp
    ΩS _ wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS' _ wS' cwS' hwS' mS' ψS' coeffS' DMS'
    hψS' hcoeffS' hexpS' innerS
  exact
    ⟨wavePacketMainTermWallReduction hExp hCoc hUni hWall F G T i ν hG hi hν K hKmax hK D rho
        hsmooth hcalc hρ π hπ μM hμM J J' π' hπ' μM' hμM' k q v b hv hb k' q' v' b' hv' hb' Ω w
        cw hw mψ ψ coeff DM hψ hcoeff hexp ΩS wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS'
        wS' cwS' hwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hexpS',
      wavePacketMainTermOriginReduction hExp F G T i ν hG hi hν K hKmax hK D rho
        hsmooth hcalc hρ π hπ μM hμM J J' π' hπ' μM' hμM' k q v b hv hb k' q' v' b' hv' hb' Ω w
        cw hw mψ ψ coeff DM hψ hcoeff hexp ΩS wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS'
        wS' cwS' hwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hexpS'⟩

/-- **Reduction of Lapid's §8 limit (p.328) to four properties of intertwining operators.** The
finite expansion of intertwining operators applied to square-integrable forms
(`IntertwiningSquareIntegrableExpansionStatement`), the cocycle relation
(`IntertwiningCocycleStatement`), unitarity on the imaginary axis
(`IntertwiningImaginaryUnitarityStatement`) and the invariance of the intertwining operator of a
Weyl element fixing the wall of a simple root `α` under translations of the parameter by `δ` with
`⟨δ, α^∨⟩ = 0` (`StandardIntertwiningWallShiftStatement`) imply the limit of the integrated main
terms, `WavePacketMainTermLimitStatement`. -/
def WavePacketMainTermLimitIntertwiningReductionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement → IntertwiningCocycleStatement.{0} →
    IntertwiningImaginaryUnitarityStatement → StandardIntertwiningWallShiftStatement →
      WavePacketMainTermLimitStatement

/-- The limit of the integrated main terms follows from the four inputs of
`WavePacketMainTermLimitIntertwiningReductionStatement`: `wavePacketMainTermLimitReduction`
applied to the chamber parametrization `standardChamberParametrization` and to
`wavePacketMainTermFamily_of_intertwining`. -/
theorem wavePacketMainTermLimitIntertwiningReduction :
    WavePacketMainTermLimitIntertwiningReductionStatement :=
  fun hExp hCoc hUni hWall =>
    wavePacketMainTermLimitReduction standardChamberParametrization
      (wavePacketMainTermFamily_of_intertwining hExp hCoc hUni hWall)

end Langlands.Global
