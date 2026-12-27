import Langlands.Endoscopy.Rigid.Global.OrdinaryCup
import Langlands.Endoscopy.Rigid.Global.TorusFamily
import Langlands.Endoscopy.Rigid.KottwitzTransport

/-! # Ordinary normalization in global torus duality -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy StableOrbit
open GroupScheme.TorusPointsTensorGalois CocharacterData
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {i : Index F} (S : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "C" => torusCoefficients (AlgebraicClosure F) (𝟙 S)
local notation "Y" => Ylat F (AlgebraicClosure F) S

omit [NumberField F] in
theorem ordinary_inner (y : Y) : y ∈ (C).inner :=
  ⟨y, KottwitzTransport.lattice_id y⟩

/-- The ordinary divisor class, transported from a splitting level to the absolute model. -/
def ordinaryDivisor (hs : i.Splits C) (f : i.PlacesAbove ιF →₀ Y)
    (hf : degree f = 0) (hn : Index.divisorNorm ιF i C f = 0) : TorusPlusTor ιF (𝟙 S) := by
  let D := (i.placeSystem ιF).chosen
  have hm : f ∈ (C).numerator D := ⟨hf, fun _ _ => ordinary_inner S _⟩
  exact onTorsion (Index.toAbsolute ιF hs) ⟨(C).divisorClass D f hm,
    Index.torsion_of_norm_zero f hm (fun y => ⟨1, one_ne_zero, by
      rw [one_smul]; exact ordinary_inner S y⟩) hn⟩

/-- On any admissible tower these representatives exhaust the ordinary torsion group. -/
theorem exists_ordinaryDivisor (hS : IsTorus S.toGrp) {T : Tower F} (hT : T.Admissible ιF)
    (x : TorusPlusTor ιF (𝟙 S)) :
    ∃ (i : Index F) (_ : i.Admissible ιF) (hs : i.Splits C) (f : i.PlacesAbove ιF →₀ Y)
      (hf : degree f = 0) (hn : Index.divisorNorm ιF i C f = 0),
      ordinaryDivisor S hs f hf hn = x := by
  obtain ⟨i, hi⟩ := exists_splitting_index (𝟙 S) hS
  obtain ⟨m, hs⟩ := T.exists_splitting_tail hi
  obtain ⟨n, y, hy⟩ := (hT.fromStage m).exists_toAbsolute_torsion hs x
  rcases y with ⟨⟨_, f, hf, rfl⟩, ht⟩
  have : Module.IsTorsionFree ℤ Y := RationalCocharacterLift.torsionFree_cocharacterLattice K
    (IsTorus.baseChange («K» := K) hS)
  exact ⟨_, hT.fromStage m n, hs n, f, hf.1, (hs n).norm_zero_of_torsion f hf ht, hy⟩

variable (ιF) in
/-- The two groups in ordinary global Tate–Nakayama duality. -/
abbrev OrdinaryTateMap := TorusPlusTor ιF (𝟙 S) ≃+
  Additive (LocallyConstantH1 Γ (affinePoints S.toGrp (CommAlgCat.of F K)))

variable {S}

/-- The finite-level formula for the ordinary isomorphism. -/
def IsOrdinaryTate (N : OrdinaryTateMap ιF S) : Prop :=
  ∀ (i : Index F), i.Admissible ιF → ∀ (hs : i.Splits C) (b : i.PlacesAbove ιF)
    (c : i.TateCocycle ιF), c.IsFundamental → ∀ (f : i.PlacesAbove ιF →₀ Y)
    (hf : degree f = 0) (hn : Index.divisorNorm ιF i C f = 0),
    (N (ordinaryDivisor S hs f hf hn)).toMul = c.ordinaryCup (q := 𝟙 S) hs b f hf hn

theorem IsOrdinaryTate.unique {N M : OrdinaryTateMap ιF S} (hN : IsOrdinaryTate N)
    (hM : IsOrdinaryTate M) (hS : IsTorus S.toGrp) {T : Tower F} (hT : T.Admissible ιF)
    (hcompat : ∀ i : Index F, i.Admissible ιF → i.InfiniteCompatibility ιF) : N = M := by
  apply AddEquiv.ext
  intro x
  obtain ⟨i, hi, hs, f, hf, hn, rfl⟩ := exists_ordinaryDivisor S hS hT x
  obtain ⟨b⟩ := hi.nonempty_places
  have hc := Index.fundamentalComponents_spec (hcompat i hi)
  exact Additive.toMul.injective ((hN i hi hs b _ hc f hf hn).trans (hM i hi hs b _ hc f hf hn).symm)

variable (ιF) in
/-- Cocharacter map induced by the quotient morphism, on absolute torsion classes. -/
def ordinaryToRigid (X : TorusObject F) : TorusPlusTor ιF (𝟙 X.S) →ₗ[ℤ] TorusPlusTor ιF X.q :=
  torusPlusMap ιF (𝟙 X.S) X.q rfl

/-- Commutativity of the ordinary square, including the normalization of the left arrow. -/
def TorusFamily.Ordinary {E : PExtension ιF} (I : TorusFamily E) : Prop :=
  ∀ (X : TorusObject F) (hX : IsTorusPair X), ∃ N : OrdinaryTateMap ιF X.S,
    IsOrdinaryTate N ∧ ∀ x, (I X hX (ordinaryToRigid ιF X x)).toMul = inflation E (N x).toMul

end Langlands.Endoscopy.Rigid.Global
