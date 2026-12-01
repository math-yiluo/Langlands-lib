import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.Induction.BlockFactors
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Group.GL.LocalFieldTopology

/-! # Character values of irreducible representations of block Levi subgroups of `GL_n`

Let `F` be a nonarchimedean local field of characteristic zero and `M = GL_{n_1}(F) × ⋯ ×
GL_{n_r}(F)` the Levi group of a block shape of `n > 0`. An irreducible admissible
representation `ρ` of `M` is an external tensor product `σ_1 ⊗ ⋯ ⊗ σ_r` of irreducible
admissible representations of the blocks, and at every `m ∈ M` whose blocks `m_i` are regular
semisimple, `ρ` has the character value `∏_i Θ_{σ_i}(m_i)`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Character

open Langlands.JacquetLanglands Langlands.BaseChange

universe u uV

/-- For a nonarchimedean local field `F` of characteristic zero, a block shape `B` of `n > 0`
and an irreducible admissible complex representation `ρ` of the block Levi group
`B.Levi F = ∏_i GL_{n_i}(F)`, there are irreducible admissible representations `σ_i` of the
blocks `GL_{n_i}(F)` such that at every `m ∈ B.Levi F` with every block `m_i` regular
semisimple, each `σ_i` has a character value `c_i` at `m_i` and `ρ` has the character value
`∏_i c_i` at `m`. -/
def LeviRegularCharacterFactorizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ B : GeneralLinear.BlockShape n,
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (B.Levi F) V) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∃ (σ : ∀ i, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size i) F))
        (hσ : ∀ i, (σ i).IsAdmissible),
        (∀ i, (σ i).IsIrreducible) ∧
        ∀ m : B.Levi F, (∀ i, IsRegularSemisimple (m i)) →
          ∃ c : Fin B.length → ℂ,
            (∀ i, HasCharacterValue (σ i).representation (hσ i) (m i) (c i)) ∧
            HasCharacterValue ρ hρ m (∏ i, c i)

theorem leviRegularCharacterFactorization :
    LeviRegularCharacterFactorizationStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn B V _ _ ρ hρ hirr
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
  have : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  have hfac := CuspidalSupport.padicLeviAdmissibleFactorization.{u, uV}
    (CharZeroLocalField.residueChar F) (CharZeroLocalField.padicField F)
    (CharZeroLocalField.topologicalData F) n hn B
  obtain ⟨σ, hσirr, hσadm, ⟨e⟩⟩ :
      ∃ σ : ∀ i, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size i) F),
        (∀ i, (σ i).IsIrreducible) ∧ (∀ i, (σ i).IsAdmissible) ∧
          Nonempty (ρ.Equiv (B.blockTensor fun i => (σ i).representation)) :=
    hfac (show SmoothRep.{0, u, uV} ℂ (B.Levi F) from SmoothRep.of ρ hρ.1) hirr hρ
  refine ⟨σ, hσadm, hσirr, fun m hm => ?_⟩
  have hval : ∀ i, ∃ c : ℂ, HasCharacterValue (σ i).representation (hσadm i) (m i) c :=
    fun i => ordinaryRegularSemisimpleCharacterValues_charZero.{u, uV} F (B.size i)
      (σ i).representation (hσadm i) (hσirr i) (m i) (hm i)
  choose c hc using hval
  refine ⟨c, hc, ?_⟩
  have hext := hasTwistedCharacterValue_external (fun i => (σ i).representation) hσadm
    (fun _ => 1) m c (fun i => (hasTwistedCharacterValue_one_iff _ _ _ _).mpr (hc i))
  rw [PiTensorProduct.map_one, hasTwistedCharacterValue_one_iff] at hext
  exact (hasCharacterValue_iff_of_equivariant ρ hρ _ _ e.toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v)
    m _).mpr hext

end Langlands.Character
