import Langlands.Global.RankinSelberg.RealStandardIntertwinerPairLProof
import Langlands.Global.RankinSelberg.RealStandardPairingReduction
import Langlands.Global.RankinSelberg.RealStandardDualPairingProof
import Langlands.LocalFactor.RealPairEpsilonNormalization

/-! # Pair epsilon factors of isomorphic and of paired real standard modules

A nonzero intertwiner between irreducible real standard modules, and a nonzero invariant
pairing between them, preserve the real pair epsilon factors, as they preserve the pair
`L`-factor denominators (`realStandardIntertwinerPairL`, `realStandardPairingPairL`).
See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean Langlands.Automorphic Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean Langlands.KFiniteDual

/-- A nonzero intertwiner between rank-matched irreducible real standard modules gives lists
whose normalizations are permutations of each other. -/
theorem realStandardIntertwiner_normalize_perm {n : ℕ} {es es' : List RealBlock}
    (he : realRank es = n) (he' : realRank es' = n)
    (heI : IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es))
    (heI' : IsIrreducibleGKModule (realStandardRep n es') (realStandardLie n es'))
    (T : realStandardKFinite n es →ₗ[ℂ] realStandardKFinite n es')
    (hT : IsRealStandardIntertwiner n (realStandardRep n es') (realStandardLie n es') es T)
    (hT0 : T ≠ 0) :
    (es.flatMap realBlockNormalize).Perm (es'.flatMap realBlockNormalize) := by
  have hdM := realStandardModule_flatMap_normalize n es
  have heM := realStandardModule_flatMap_normalize n es'
  have hdI' := isIrreducibleGKModule_of_realStandardModule_eq heI hdM.symm
  have heI'' := isIrreducibleGKModule_of_realStandardModule_eq heI' heM.symm
  have hTi : Function.Injective T := by
    have hKer := hT.isGKSubmodule_ker
    rcases heI.2 _ hKer.1 hKer.2 with h | h
    · exact LinearMap.ker_eq_bot.mp h
    · exact (hT0 (LinearMap.ker_eq_top.mp h)).elim
  have hinj : RealInjectiveIntertwinerExists n es es' := ⟨T, hTi, hT⟩
  obtain ⟨S, hSi, hS⟩ := RealInjectiveIntertwinerExists.of_eq hdM.symm heM.symm hinj
  have hS0 : S ≠ 0 := by
    intro h
    have := hdI'.1
    obtain ⟨f, hf⟩ := exists_ne (0 : Langlands.Automorphic.realStandardKFinite n
      (es.flatMap realBlockNormalize))
    apply hf
    apply hSi
    simp [h]
  exact realStandardEllipticCartanReduction
    RealStandardEllipticCartan.realStandardEllipticCartanComparison n _ _
    ((realRank_flatMap_normalize es).trans he) ((realRank_flatMap_normalize es').trans he')
    (fun _ => weight_pos_of_mem_flatMap_normalize) (fun _ => weight_pos_of_mem_flatMap_normalize)
    hdI' heI'' S hS ⟨hSi, hS.surjective heI'' hS0⟩

/-- **Epsilon invariance.** A nonzero intertwiner between rank-matched irreducible real
standard modules preserves the real pair epsilon factors against any real block list, in
either slot. -/
theorem realStandardIntertwinerPairEpsilon {n : ℕ} {es es' : List RealBlock}
    (he : realRank es = n) (he' : realRank es' = n)
    (heI : IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es))
    (heI' : IsIrreducibleGKModule (realStandardRep n es') (realStandardLie n es'))
    (T : realStandardKFinite n es →ₗ[ℂ] realStandardKFinite n es')
    (hT : IsRealStandardIntertwiner n (realStandardRep n es') (realStandardLie n es') es T)
    (hT0 : T ≠ 0) (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon es xs a c hc s = realPairEpsilon es' xs a c hc s ∧
      realPairEpsilon xs es a c hc s = realPairEpsilon xs es' a c hc s := by
  have hPerm := realStandardIntertwiner_normalize_perm he he' heI heI' T hT hT0
  exact ⟨realPairEpsilon_eq_of_normalize_perm hPerm (List.Perm.refl _) a c hc s,
    realPairEpsilon_eq_of_normalize_perm (List.Perm.refl _) hPerm a c hc s⟩

open RealStandardPairingReduction in
/-- **Epsilon factors of paired modules.** Let the real standard modules of `ds` and `dds`
be irreducible, of rank `n`, and carry a nonzero invariant pairing. Then `dds` and
`ds.map dualBlock` have the same real pair epsilon factors against any real block list, in
either slot. -/
theorem realStandardPairingPairEpsilon {n : ℕ} {ds dds : List RealBlock}
    (hds : realRank ds = n) (hdds : realRank dds = n)
    (hirr : IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds))
    (hirr' : IsIrreducibleGKModule (realStandardRep n dds) (realStandardLie n dds))
    (P : realStandardKFinite n ds →ₗ[ℂ] realStandardKFinite n dds →ₗ[ℂ] ℂ)
    (hP : IsRealStandardInvariantPairing n ds dds P) (hP0 : P ≠ 0)
    (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ) :
    realPairEpsilon dds xs a c hc s =
        realPairEpsilon (ds.map RealLocalJacquet.dualBlock) xs a c hc s ∧
      realPairEpsilon xs dds a c hc s =
        realPairEpsilon xs (ds.map RealLocalJacquet.dualBlock) a c hc s := by
  set ds' := ds.map RealLocalJacquet.dualBlock with hds'_def
  have hds' : realRank ds' = n := (RealLocalJacquet.realRank_map_dualBlock ds).trans hds
  obtain ⟨Q, hQ0, hQsep⟩ := realStandardDualPairing n ds hds hirr
  have hQ : IsRealStandardInvariantPairing n ds ds' Q := hQ0
  have hgk := isRealGKModule_realStandardModule n ds
  have hirrD := RealContragredient.isIrreducible_kDual hgk hirr (realStandardAdmissible n ds)
  have hinj := toKDual_injective hQ hQsep
  have hsurj : Function.Surjective (toKDual hQ) := by
    rcases hirrD.2 _ (range_toKDual_rep hQ) (range_toKDual_lie hQ) with h | h
    · exfalso
      have := realStandardNontrivial n ds' hds'
      obtain ⟨x, hx⟩ := exists_ne (0 : realStandardKFinite n ds')
      apply hx
      apply hinj
      rw [map_zero]
      exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_range_self _ x)
    · exact LinearMap.range_eq_top.1 h
  let E := LinearEquiv.ofBijective (toKDual hQ) ⟨hinj, hsurj⟩
  have hE : ∀ x, E x = toKDual hQ x := fun _ => rfl
  have hirrD' : IsIrreducibleGKModule (realStandardRep n ds') (realStandardLie n ds') := by
    refine ⟨realStandardNontrivial n ds' hds', fun W hWK hWL => ?_⟩
    have hmapK : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ),
        ∀ w ∈ W.map (toKDual hQ), kDualRep (realStandardRep n ds) k w ∈ W.map (toKDual hQ) := by
      rintro k _ ⟨h, hh, rfl⟩
      exact ⟨_, hWK k h hh, toKDual_rep hQ k h⟩
    have hmapL : ∀ (Y : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ w ∈ W.map (toKDual hQ), RealContragredient.dualLie hgk Y w ∈ W.map (toKDual hQ) := by
      rintro Y _ ⟨h, hh, rfl⟩
      exact ⟨_, hWL Y h hh, toKDual_lie hQ Y h⟩
    rcases hirrD.2 _ hmapK hmapL with h | h
    · left
      rw [← Submodule.comap_map_eq_of_injective hinj W, h, Submodule.comap_bot,
        LinearMap.ker_eq_bot.2 hinj]
    · right
      rw [← Submodule.comap_map_eq_of_injective hinj W, h, Submodule.comap_top]
  let T : realStandardKFinite n dds →ₗ[ℂ] realStandardKFinite n ds' :=
    E.symm.toLinearMap ∘ₗ toKDual hP
  have hT : IsRealStandardIntertwiner n (realStandardRep n ds') (realStandardLie n ds') dds T := by
    refine isRealStandardIntertwiner_of_map (fun k f => ?_) (fun X f => ?_)
    · change E.symm (toKDual hP (realStandardRep n dds k f)) =
        realStandardRep n ds' k (E.symm (toKDual hP f))
      rw [LinearEquiv.symm_apply_eq, hE, toKDual_rep, toKDual_rep, ← hE,
        LinearEquiv.apply_symm_apply]
    · change E.symm (toKDual hP (realStandardLie n dds (1 ⊗ₜ X) f)) =
        realStandardLie n ds' (1 ⊗ₜ X) (E.symm (toKDual hP f))
      rw [LinearEquiv.symm_apply_eq, hE, toKDual_lie, toKDual_lie, ← hE,
        LinearEquiv.apply_symm_apply]
  have hT0 : T ≠ 0 := by
    intro hT0
    apply hP0
    apply LinearMap.ext₂
    intro f h
    have h1 : E.symm (toKDual hP h) = 0 := LinearMap.congr_fun hT0 h
    rw [LinearEquiv.map_eq_zero_iff] at h1
    rw [← toKDual_apply_apply hP, h1]
    rfl
  exact realStandardIntertwinerPairEpsilon hdds hds' hirr' hirrD' T hT hT0 xs a c hc s

end Langlands.Global.RankinSelbergGlobal
