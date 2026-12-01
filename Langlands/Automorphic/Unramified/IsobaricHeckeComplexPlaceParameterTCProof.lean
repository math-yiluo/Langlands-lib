import Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersStatement
import Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery

/-!
# Proof of the totally complex Hecke-family complex-place parameter comparison

`isobaricHeckeComplexPlaceParameterTC` proves
`IsobaricHeckeComplexPlaceParameterTCStatement`. Euler constituent recovery over the totally
complex field identifies the constituents of the isobaric data, with multiplicities, with the
`GL(1)` realizations of the Hecke characters. The complex-place parameters of these rank-one
classes are the singletons of the parameters of the characters.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Automorphic.RankOneHecke

/-- Over a totally complex field, under totally complex Euler constituent recovery, isobaric
data at a Hecke-family Euler endpoint have, at every complex place, exactly the
complex-place parameter lists of the family. -/
theorem isobaricHeckeComplexPlaceParameterTC :
    IsobaricHeckeComplexPlaceParameterTCStatement.{uF, uV} := by
  intro hrec F _ _ _ _ n A χ hχ v ds
  obtain ⟨k, σ, hσ, t, ht, hst⟩ := hχ.exists_sameEulerPolynomials_rankOne
  obtain ⟨e, he⟩ := hrec F k n σ (fun i => cuspidalClass (χ i)) t
    (fun i => cuspidalSystem.{uF, uV} (χ i)) ht
    (fun i => cuspidalClass_hasSpectralSystem.{uF, uV} (χ i)) hst
  have hA : Finset.univ.val.map (fun i => cuspidalClass (χ i)) = A := by
    rw [← hσ, funext he, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
    rfl
  exact IsobaricData.hasComplexPlaceParameter_iff_of_eq_map hA v ds

end Langlands.Automorphic.Unramified
