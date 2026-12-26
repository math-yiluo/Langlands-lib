import Langlands.Endoscopy.CoTempered.StarCentralField
import Langlands.Endoscopy.CoTempered.StarInducingFieldProof
import Langlands.Endoscopy.Classification.TraceScalarProof
import Langlands.Endoscopy.Parameter.ExtremalPairing

/-! # The occurrence and the generator in the tempered packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.FiniteRepresentation Matrix
universe u g r i o t v k l

namespace StarFieldModels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} (M : StarFieldModels P B)

/-- The norm insertion into a tempered Arthur representative has the
original character at every Arthur argument. -/
theorem tempered_param (y : Key K) (ht : y.G.Tempered y.ψ) :
    ∃ (φ : LRep nonarchimedean (weilSubgroup P.F P.E) y.G.degree), ∃ ψ,
      aClassOf ψ = y.ψ.val ∧ ∀ w d a, trace (ψ.val ((w,d),a)).val =
        trace (φ.val (M.move y w,d)).val := by
  obtain ⟨ψ,hψ,ha⟩ := ht
  let e := M.move y
  let U := transportARep e.toMulEquiv e.symm.continuous ψ
  refine ⟨associatedArtinRep U,ψ,hψ,?_⟩
  intro w d a
  have act (s : SL₂) : ψ.val ((w,d),s) = ψ.val ((w,d),1) := by
    calc
      _ = ψ.val (((w,d),1) * (1,s)) := by simp
      _ = _ := by rw [map_mul, ha, mul_one]
  change trace (ψ.val ((w,d),a)).val =
    trace (ψ.val ((e.symm (e w),d),(artinNorm P.F P.E).diagonal (e w))).val
  rw [e.symm_apply_apply, act a, act ((artinNorm P.F P.E).diagonal (e w))]

/-- At odd Arthur length a block whose character is that of the first tensor
factor of a good block is good at a key with the same sign. -/
theorem central_good (x z : Key K) (b c : B.C.Block) (ho : Odd (B.C.arthurDim b))
    (hs : M.sign (B.P x).group = M.sign (B.P z).group)
    (h : ∀ w d a, trace ((M.rep c).val ((w,d),a)).val = trace ((M.first b).val (w,d)).val)
    (hg : B.C.goodType (B.P x).group b) : B.C.goodType (B.P z).group c := by
  let W := ↥(weilSubgroup P.F P.E)
  let D := (weilAction P.lift).prodTrivial SL₂
  let f := MonoidHom.fst (W × SL₂) SL₂
  let U := (M.first b).val.comp f
  have hi : (matrixObject U).IsIrreducible :=
    (isIrreducible_restrict_iff f (fun g => ⟨(g,1),rfl⟩) _).mpr (M.simple b)
  have hU : (matrixObject U).representation.IsSemisimpleRepresentation := by
    have : (matrixObject U).representation.IsIrreducible := hi
    infer_instance
  have he : (matrixObject (M.rep c).val).representation.character =
      (matrixObject U).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (toLin' ((M.rep c).val t).val) =
      LinearMap.trace ℂ _ (toLin' (U t).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h t.1.1 t.1.2 t.2
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    ((completeReducibility P.F P.E _).2 (M.rep c)) hU he
  apply (M.good _ _).mpr
  rw [← hs]
  apply HasParity.pull e
  have hp : HasParity D (M.first b).val (M.sign (B.P x).group * (-1) ^ (B.C.arthurDim b - 1)) :=
    (M.tensor b).parity_first (k := nonarchimedean) (G := W) (D := D) ((M.good _ _).mp hg)
  have hEven : Even (B.C.arthurDim b - 1) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j, by omega⟩
  rw [hEven.neg_one_pow, mul_one] at hp
  obtain ⟨hε,T,⟨hT,hI⟩,hS⟩ := hp
  exact ⟨hε,T,⟨hT,fun t => hI t.1⟩,hS⟩

end StarFieldModels

namespace StarCentralModel
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} {M : StarFieldModels P B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ρ : Λ} {x y : Key K} {b : B.C.Block}
    {d : (B.packet y).Occ} (C : StarCentralModel M S ρ x b y d)

/-- A good block of the parameter at `z` lies in its indexed good family. -/
private theorem index_of_good (z : Key K) {c : B.C.Block} (hc : c ∈ (B.P z).blocks)
    (hg : B.C.goodType (B.P z).group c) : ∃ j, (B.P z).block j = c := by
  rcases Multiset.mem_add.mp hc with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · exact ((B.P z).other _ h).1 hg |>.elim
    · obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h
      exact ⟨j,hj⟩
  · obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact ((B.P z).other _ hj).2 hg |>.elim

/-- Heterogeneously equal matrix representations have the same traces. -/
private theorem trace_heq {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}
    (U : LRep nonarchimedean W m) (U' : LRep nonarchimedean W n)
    (e : m = n) (h : HEq U U') (t : LSource nonarchimedean W) :
    trace (U.val t).val = trace (U'.val t).val := by
  subst n
  rw [eq_of_heq h]

/-- An irreducible model embedded in a finite sum of irreducible models is
isomorphic to one of the summands. -/
private theorem constituent {H : LocalGroup.{g}} {U : Type*} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ H.X U} {J : Type o} [Fintype J] (q : J → H.Irr.{g,r})
    (Z : Summands π (fun j => (H.model (q j)).representation)) (τ : H.Irr.{g,r})
    (ι : (H.model τ).representation.IntertwiningMap π) (hi : Function.Injective ι) :
    ∃ j, τ = q j := by
  have ht : (H.model τ).representation.IsIrreducible := TraceScalarProof.model_isIrreducible H τ
  let _ : Nontrivial (H.model τ).obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H.X) (H.model τ).representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : (H.model τ).obj)
  by_contra! he
  have hz (j : J) : Z.proj j (ι v) = 0 := by
    let f := (Z.proj j).comp ι
    have hj : (H.model (q j)).representation.IsIrreducible :=
      TraceScalarProof.model_isIrreducible H (q j)
    have hf : f = 0 := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left
      (fun h => he j (TraceScalarProof.eq_of_equiv H τ (q j) ⟨f.ofBijective h⟩))
    exact DFunLike.congr_fun hf v
  apply hv
  apply hi
  rw [map_zero, ← Z.total (ι v)]
  simp [hz]

/-- At odd length and good type the central block is a generator of the
indexed good family with the dimension and character of `δ`. -/
private theorem marked {p : B.Presentation x} (A : StarInducing.{u,g,r,i,o,t,v,k} p)
    (M : StarFieldModels (A.F.place A.base) B) (hδ : HEq A.F.δ (M.first (p.gl A.j)))
    (C : StarCentralModel M S ρ x (p.gl A.j) y d) (ho : Odd A.F.b.val)
    (hg : B.C.goodType (B.P x).group (p.gl A.j)) :
    ∃ j, (B.P C.z).family.dim j = A.F.h.val * A.F.a.val ∧ ∀ w t a,
      trace ((B.block C.z.G C.z.field_eq ((B.P C.z).block j)).val ((w,t),a)).val =
        trace (A.F.δ.val (M.move C.z w,t)).val := by
  obtain ⟨c,hc,he⟩ := C.block
  have h := M.central_good x C.z _ c (A.adim.symm ▸ ho) C.sign he hg
  obtain ⟨j,hj⟩ := index_of_good C.z hc h
  refine ⟨j,?_,?_⟩
  · change B.C.dim ((B.P C.z).block j) = _
    rw [hj, ← A.ldim]
    have h₁ := he 1 1 1
    change trace ((M.rep c).val 1).val = trace ((M.first (p.gl A.j)).val 1).val at h₁
    simpa using h₁
  · intro w t a
    rw [hj, M.at_key, he]
    exact trace_heq _ _ A.ldim hδ.symm _

end StarCentralModel

set_option maxHeartbeats 1000000 in
open StarCentralModel in
/-- Every tempered representation allowed by `HNTTempered` is an actual packet
occurrence with `StarTempered` coordinates. -/
theorem starCentralField : StarCentralFieldStatement.{u,g,r,i,o,t,v,k,l} := by
  intro V _ _ K B x p A M ha hδ Λ S ρ y d hxy hy central H τ hτ
  by_cases h : Even A.F.b.val
  · obtain ⟨φ,ψ,hψ,he⟩ := M.tempered_param y hy
    exact ⟨y,d,hτ.2.1 h,⟨⟨hxy,hy,⟨M.move y,M.agrees y⟩,φ,⟨ψ,hψ,he⟩,none,
      (fun _ hj => nomatch hj),fun ho => (Nat.not_even_iff_odd.mpr ho h).elim,fun _ _ => rfl⟩⟩⟩
  have ho := Nat.not_even_iff_odd.mp h
  obtain ⟨C⟩ := central ho
  have hin := hτ.2.2 h
  rw [ha] at hin
  obtain ⟨L,ι,hi⟩ := hin
  have e := C.group H L
  subst H
  obtain ⟨J,fin,f,⟨Z⟩⟩ := C.split L
  obtain ⟨j,hj⟩ := constituent (fun i => (B.packet C.z).label (f i)) Z τ ι hi
  refine ⟨C.z,f j,by rw [hj],?_⟩
  obtain ⟨φ,ψ,hψ,he⟩ := M.tempered_param C.z C.temp
  by_cases hg : B.C.goodType (B.P x).group (p.gl A.j)
  · obtain ⟨i,hd,ht⟩ := marked A M hδ C ho hg
    exact ⟨⟨C.same,C.temp,⟨M.move C.z,M.agrees C.z⟩,φ,⟨ψ,hψ,he⟩,some i,
      fun k hk => by cases hk; exact hd,fun _ _ => ⟨i,rfl,ht⟩,fun _ hbad => (hbad hg).elim⟩⟩
  · exact ⟨⟨C.same,C.temp,⟨M.move C.z,M.agrees C.z⟩,φ,⟨ψ,hψ,he⟩,none,
      (fun _ hj => nomatch hj),fun _ hgood => (hg hgood).elim,fun _ _ => rfl⟩⟩

end Langlands.Endoscopy.CoTempered
