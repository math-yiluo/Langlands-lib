import Langlands.GroupScheme.Rational.NumberFieldSplitTypeE7CartanFaceVanishingReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE7HasseInputs

/-!
# Cocycle vanishing for simply connected split Cartan faces of type `E_8`

Let `G` be a simply connected group over a totally complex number field with a split
pinning whose Cartan matrix embeds in `CartanMatrix.E 8` on a proper set of vertices.
`NumberFieldSplitTypeE8CartanFaceVanishingReductionStatement` says that every cocycle of
such a group on a finite Galois field cover is trivial, provided that this holds for inner
quasi-split groups of type `E_6` and for quasi-split groups of type `E_7`. It is proved by
`numberFieldSplitTypeE8CartanFaceVanishingReduction`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

private theorem not_isSimplyLaced_B_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ (CartanMatrix.B n).IsSimplyLaced := by
  let i : Fin n := ⟨n - 2, by omega⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval : n - 2 = n - 1 := congrArg Fin.val h
    omega
  have hsucc : i.val + 1 = j.val := by
    change n - 2 + 1 = n - 1
    omega
  intro h
  have hh := h hij
  change CartanMatrix.B n i j = 0 ∨ CartanMatrix.B n i j = -1 at hh
  simp [CartanMatrix.B, hij, hsucc, j] at hh

/-- A split simply connected absolutely almost-simple group over a totally complex number
field whose Cartan matrix embeds in `CartanMatrix.E 8` on a proper set of vertices has
trivial cocycles on finite Galois field covers, given this vanishing for inner quasi-split
type `E_6` and for quasi-split type `E_7`: the group is of type `A`, `D`, `E_6` or `E_7`. -/
private theorem isTrivial_of_split_typeE8CartanFaceFactor
    (hE₆ : NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u})
    (hE₇ : NumberFieldTotallyComplexTypeE7Statement.{u})
    {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (hsc : IsSimplyConnected G)
    (habs : IsAbsolutelyAlmostSimple G) (hsplit : HasSplitMaximalTorus G)
    (f : d.Vertex ↪ Fin 8) (hf : ¬ Function.Surjective f)
    (hcart : ∀ a b, d.cartan a b = CartanMatrix.E 8 (f a) (f b))
    {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ξ : Cocycle G (GaloisCocycle.cover K L)) : ξ.IsTrivial := by
  have hmarked := d.mem_distinguishedVertices_of_hasSplitMaximalTorus hsplit
  have hqs := d.isQuasiSplit_of_all_vertices_distinguished hmarked
  have hstar (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (a : d.Vertex) :
      d.star σ a = a := by
    apply Subtype.ext
    change (d.pinning.starAction σ).val.indexEquiv a.val = a.val
    rw [(quasiSplitStarCriterion K G hqs d.pinning).mp hsplit σ]
    rfl
  have hlaced {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (e : d.Vertex ≃ Fin n)
      (hM : ∀ a b, d.cartan a b = M (e a) (e b)) : M.IsSimplyLaced := by
    intro i j hij
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    have hab : a ≠ b := fun h => hij (congrArg e h)
    change M (e a) (e b) = 0 ∨ M (e a) (e b) = -1
    rw [← hM a b, hcart a b]
    exact CartanMatrix.isSimplyLaced_E 8 (f.injective.ne hab)
  have hrank {n : ℕ} (e : d.Vertex ≃ Fin n) : n < 8 := by
    have hns : ¬ Function.Surjective (f ∘ e.symm) := fun h => hf (fun x => by
      obtain ⟨a, ha⟩ := h x
      exact ⟨e.symm a, ha⟩)
    simpa using Fintype.card_lt_of_injective_not_surjective (f ∘ e.symm)
      (f.injective.comp e.symm.injective) hns
  have hK : IsTotallyComplex K := inferInstance
  have hlocal := ξ.locallyTrivial_of_totallyComplex hK hsc
  rcases absolutelyAlmostSimpleCartanClassification K G d habs with
    ⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ |
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, _⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact numberFieldInnerTypeASimplyConnectedGaloisHasseKernel_of_reducedNormLocality
      Langlands.CentralSimple.numberFieldReducedNormLocality K G d n hsc habs
      ⟨hn, ⟨e, he⟩, hstar⟩ L ξ hlocal
  · exact (not_isSimplyLaced_B_of_two_le hn (hlaced e he)).elim
  · have hC := hlaced e he
    have hB : (CartanMatrix.B n).IsSimplyLaced := by
      simpa only [CartanMatrix.C_transpose] using
        (Matrix.isSimplyLaced_transpose (CartanMatrix.C n)).mpr hC
    exact (not_isSimplyLaced_B_of_two_le hn hB).elim
  · let v : Fin n := ⟨0, by omega⟩
    exact numberFieldTypeDVectorVertexHasse K G d n e hn hsc habs he
      (fun σ a _ => hstar σ a) ⟨e.symm v, by simp [v], hmarked _⟩ L ξ hlocal
  · exact hE₆ K hK G d e hsc habs he hqs hstar L ξ
  · exact hE₇ K G d e hsc habs he hqs L ξ
  · exact (Nat.lt_irrefl _ (hrank e)).elim
  · exact (CartanMatrix.not_isSimplyLaced_F₄ (hlaced e he)).elim
  · exact (CartanMatrix.not_isSimplyLaced_G₂ (hlaced e he)).elim

/-- Vanishing for inner quasi-split groups of type `E_6` and for quasi-split groups of
type `E_7` over totally complex number fields implies vanishing for a split simply
connected group whose Cartan matrix embeds in a proper set of simple vertices of `E_8`, on
every finite Galois field cover. -/
def NumberFieldSplitTypeE8CartanFaceVanishingReductionStatement : Prop :=
  NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u} →
    NumberFieldTotallyComplexTypeE7Statement.{u} →
    ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
      (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
      (p : SplitPinning G) (f : p.base.support ↪ Fin 8), IsSimplyConnected G →
      ¬ Function.Surjective f →
      (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (f a) (f b)) →
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        (ξ : Cocycle G (GaloisCocycle.cover K L)), ξ.IsTrivial

/-- Decompose into split absolutely almost-simple factors and apply the type `A`, `D`,
`E_6` and `E_7` results to their cocycles on the original cover. -/
theorem numberFieldSplitTypeE8CartanFaceVanishingReduction :
    NumberFieldSplitTypeE8CartanFaceVanishingReductionStatement.{u} := by
  intro hE₆ hE₇ K _ _ _ G _ p f hsc hf hcart L _ _ _ _ ξ
  let P := hsc.almostSimpleProduct
  apply Cocycle.IsTrivial.of_map_retract P.iso.hom P.iso.inv P.iso.hom_inv_id
  apply Cocycle.isTrivial_of_pi
  intro i
  let hsem := hsc.isSemisimple
  let F := P.factorMaximalTorus hsem.isConnectedReductive p.inclusion p.isSplitTorus
    p.isMaximalTorus i
  have ha := P.isAlmostSimple i
  let hred := ha.isSemisimple.isConnectedReductive
  let : IsAffineHom (P.factor i).X.hom := hred.isAffineHom
  let : Smooth (P.factor i).X.hom := hred.smooth
  let : LocallyOfFiniteType (P.factor i).X.hom := inferInstance
  have habs : IsAbsolutelyAlmostSimple (P.factor i) :=
    ⟨ha, AlmostSimpleFieldAscent.of_split_maximalTorus (K := AlgebraicClosure K) ha
      F.torus F.subgroupHom F.split F.isMaximalTorus⟩
  obtain ⟨J, hJ, Q, hQ, hredQ⟩ :=
    rootDatumExistence K (P.factor i) hred F.torus F.split F.subgroupHom F.isMaximalTorus
  let : Finite J := hJ
  let : Q.IsReduced := hredQ
  let B := F.inducedBase P hsem p hQ
  let q : SplitPinning (P.factor i) :=
    { isConnectedReductive := hred
      torus := F.torus
      inclusion := F.subgroupHom
      isSplitTorus := F.split
      isMaximalTorus := F.isMaximalTorus
      rootIndex := J
      rootDatum := Q
      isRootDatum := hQ
      isReduced := hredQ
      base := B
      pinning := RootPinning.ofSplitMaximalTorus hred F.split F.subgroupHom
        F.isMaximalTorus Q hQ B }
  obtain ⟨d⟩ := titsIndexExistence K (P.factor i) ha.isSemisimple
  obtain ⟨v, hv⟩ := d.exists_cartanEquiv_of_splitPinning q
  let e := F.simpleRootIndexEquiv P hsem p hQ
  let g : d.Vertex ↪ Fin 8 :=
    ⟨fun a => f (e (v a)).val, f.injective.comp (Subtype.val_injective.comp
      (e.injective.comp v.injective))⟩
  have hg : ¬ Function.Surjective g := fun h => hf (fun x => by
    obtain ⟨a, ha⟩ := h x
    exact ⟨(e (v a)).val, ha⟩)
  refine isTrivial_of_split_typeE8CartanFaceFactor hE₆ hE₇ d (P.isSimplyConnected i) habs
    ⟨F.torus, F.subgroupHom, F.split, F.isMaximalTorus⟩ g hg ?_ _
  intro a b
  calc
    d.cartan a b = Q.pairing (v a).val (v b).val := (hv a b).symm
    _ = p.rootDatum.pairing (e (v a)).val.val (e (v b)).val.val :=
      (F.pairing_simpleRootIndexEquiv P hsem p hQ (v a) (v b)).symm
    _ = CartanMatrix.E 8 (g a) (g b) := hcart _ _

end Langlands.GroupScheme
